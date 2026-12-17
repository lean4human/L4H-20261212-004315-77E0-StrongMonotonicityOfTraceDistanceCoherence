import Target
import CoherenceBounds

open Matrix Finset CoherenceBounds
open scoped ComplexOrder

private noncomputable def rankOne {n : ℕ} (r : ℝ) (v : Fin n → ℂ) : Mat n :=
  r • Matrix.vecMulVec v (star v)

private theorem rankOne_psd {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (v : Fin n → ℂ) :
    (rankOne r v).PosSemidef :=
  (posSemidef_vecMulVec_self_star v).smul hr

private noncomputable def first : Mat 5 := rankOne (1 / 4) ![1, 1, 0, 0, 0]

private noncomputable def second : Mat 5 := rankOne (1 / 6) ![0, 0, 1, 1, 1]

private noncomputable def negative : Mat 5 := rankOne (1 / 4) ![1, -1, 0, 0, 0]

private noncomputable def diagonalWitness : Mat 5 := diagonal ![1 / 2, 1 / 2, 0, 0, 0]

private noncomputable def rho : Mat 5 := first + second

private theorem trace_rho : rho.trace = 1 := by
  norm_num [rho, first, second, rankOne, Matrix.trace, diag_apply, Fin.sum_univ_succ,
    Matrix.vecMulVec, Complex.real_smul, Matrix.smul_apply]

private theorem rho_psd : rho.PosSemidef :=
  (rankOne_psd _ (by norm_num) _).add (rankOne_psd _ (by norm_num) _)

private theorem input_upper : coherence 5 rho ≤ 1 := by
  apply csInf_le (costs_bdd_below rho)
  refine ⟨diagonalWitness, second, negative, ⟨?_, ?_, ?_⟩,
    rankOne_psd _ (by norm_num) _, rankOne_psd _ (by norm_num) _, ?_, ?_⟩
  · apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff, Complex.div_re, Complex.div_im,
      Complex.normSq]
  · norm_num [diagonalWitness, trace_diagonal, Fin.sum_univ_succ]
  · intro i j h
    exact diagonal_apply_ne _ h
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [rho, first, second, negative, diagonalWitness,
      rankOne, Matrix.vecMulVec, Matrix.diagonal_apply, Complex.real_smul, Matrix.smul_apply]
  · norm_num [second, negative, rankOne, Matrix.trace, diag_apply, Fin.sum_univ_succ,
      Matrix.vecMulVec, Complex.real_smul, Matrix.smul_apply, Complex.div_re, Complex.div_im,
      Complex.normSq]

private abbrev outputDim (k : Fin 2) : ℕ := 2 + k.val

private def inputIndex (k : Fin 2) (i : Fin (outputDim k)) : Fin 5 :=
  ⟨i.val + 2 * k.val, by have hk := k.isLt; have hi := i.isLt; dsimp [outputDim] at hi; omega⟩

private def kraus (k : Fin 2) : Matrix (Fin (outputDim k)) (Fin 5) ℂ :=
  Matrix.of fun i j => if inputIndex k i = j then 1 else 0

private theorem outputDim_pos (k : Fin 2) : 0 < outputDim k := by
  unfold outputDim
  omega

private theorem inputIndex_injective (k : Fin 2) : Function.Injective (inputIndex k) := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change i.val + 2 * k.val = j.val + 2 * k.val at hh
  omega

private theorem kraus_incoherent (k : Fin 2) (i : Fin 5) (a b : Fin (outputDim k))
    (h : a ≠ b) : kraus k a i = 0 ∨ kraus k b i = 0 := by
  by_cases hi : inputIndex k a = i
  · right
    have hn : inputIndex k b ≠ i := fun hb => h (inputIndex_injective k (hi.trans hb.symm))
    simp [kraus, hn]
  · left
    simp [kraus, hi]

private theorem kraus_complete : (∑ k : Fin 2, (kraus k).conjTranspose * kraus k) = 1 := by
  have entry (k : Fin 2) (i j : Fin 5) : ((kraus k).conjTranspose * kraus k) i j =
      ∑ a : Fin (outputDim k), if inputIndex k a = j then (if inputIndex k a = i then 1 else 0) else 0 := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, kraus, mul_ite]
  apply Matrix.ext
  intro i j
  simp only [Fin.sum_univ_two, Matrix.add_apply, entry, Matrix.one_apply]
  change ((∑ a : Fin 2, if inputIndex 0 a = j then (if inputIndex 0 a = i then (1 : ℂ) else 0) else 0) +
    (∑ a : Fin 3, if inputIndex 1 a = j then (if inputIndex 1 a = i then (1 : ℂ) else 0) else 0)) =
      if i = j then 1 else 0
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, inputIndex, Fin.mk.injEq]

private noncomputable def branch (k : Fin 2) : Mat (outputDim k) :=
  kraus k * rho * (kraus k).conjTranspose

private theorem branch_apply (k : Fin 2) (i j : Fin (outputDim k)) :
    branch k i j = rho (inputIndex k i) (inputIndex k j) := by
  simp [branch, Matrix.mul_apply, Matrix.conjTranspose_apply, kraus, ite_mul, mul_ite]

private theorem branch_zero : branch 0 = (1 / 2 : ℂ) • uniform 2 := by
  apply Matrix.ext
  intro i j
  rw [branch_apply]
  change Fin 2 at i j
  fin_cases i <;> fin_cases j <;> norm_num [inputIndex, rho, first, second, rankOne,
    Matrix.vecMulVec, Complex.real_smul, Matrix.smul_apply, uniform_apply]

private theorem branch_one : branch 1 = (1 / 2 : ℂ) • uniform 3 := by
  apply Matrix.ext
  intro i j
  rw [branch_apply]
  change Fin 3 at i j
  fin_cases i <;> fin_cases j <;> norm_num [inputIndex, rho, first, second, rankOne,
    Matrix.vecMulVec, Complex.real_smul, Matrix.smul_apply, uniform_apply]

private theorem branch_probability (k : Fin 2) : (branch k).trace.re = 1 / 2 := by
  fin_cases k
  · change (branch 0).trace.re = 1 / 2
    rw [branch_zero]
    norm_num [Matrix.trace, diag_apply, Fin.sum_univ_succ, Matrix.smul_apply, uniform_apply,
      Complex.div_re, Complex.div_im, Complex.normSq]
  · change (branch 1).trace.re = 1 / 2
    rw [branch_one]
    norm_num [Matrix.trace, diag_apply, Fin.sum_univ_succ, Matrix.smul_apply, uniform_apply,
      Complex.div_re, Complex.div_im, Complex.normSq]

private theorem normal_branch_zero :
    ((((branch 0).trace.re : ℝ) : ℂ)⁻¹) • branch 0 = uniform 2 := by
  rw [branch_probability, branch_zero]
  change (((1 / 2 : ℝ) : ℂ)⁻¹) • (1 / 2 : ℂ) • (uniform 2 : Mat 2) = uniform 2
  rw [smul_smul]
  norm_num

private theorem normal_branch_one :
    ((((branch 1).trace.re : ℝ) : ℂ)⁻¹) • branch 1 = uniform 3 := by
  rw [branch_probability, branch_one]
  change (((1 / 2 : ℝ) : ℂ)⁻¹) • (1 / 2 : ℂ) • (uniform 3 : Mat 3) = uniform 3
  rw [smul_smul]
  norm_num

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have impossible := h 5 2 outputDim rho kraus (by decide) outputDim_pos rho_psd trace_rho
    kraus_incoherent kraus_complete
  change (∑ k : Fin 2, if 0 < (branch k).trace.re then
      (branch k).trace.re * coherence (outputDim k) ((((branch k).trace.re : ℂ)⁻¹) • branch k)
      else 0) ≤ coherence 5 rho at impossible
  rw [Fin.sum_univ_two, normal_branch_zero, normal_branch_one, branch_probability,
    branch_probability] at impossible
  norm_num at impossible
  have lower0 := uniform_lower (n := 2) (by decide)
  have lower1 := uniform_lower (n := 3) (by decide)
  norm_num at lower0 lower1
  change (1 / 2) * coherence 2 (uniform 2) + (1 / 2) * coherence 3 (uniform 3) ≤ coherence 5 rho at impossible
  linarith [input_upper]

import Mathlib

open Matrix Finset
open scoped ComplexOrder

namespace CoherenceBounds

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def DiagonalState (n : ℕ) (D : Mat n) : Prop :=
  D.PosSemidef ∧ D.trace = 1 ∧ ∀ i j, i ≠ j → D i j = 0

def costs (n : ℕ) (A : Mat n) : Set ℝ :=
  {v | ∃ D P N : Mat n, DiagonalState n D ∧ P.PosSemidef ∧ N.PosSemidef ∧
    P - N = A - D ∧ v = (Matrix.trace (P + N)).re}

noncomputable def coherence (n : ℕ) (A : Mat n) : ℝ := sInf (costs n A)

noncomputable def sumEntries {n : ℕ} (M : Mat n) : ℝ :=
  ∑ i, ∑ j, (M i j).re

private theorem sumEntries_sub {n : ℕ} (M N : Mat n) :
    sumEntries (M - N) = sumEntries M - sumEntries N := by
  simp [sumEntries, Complex.sub_re, Finset.sum_sub_distrib]

private theorem sumEntries_diagonal {n : ℕ} {D : Mat n} (hD : DiagonalState n D) :
    sumEntries D = 1 := by
  have diag (i : Fin n) : (∑ j, (D i j).re) = (D i i).re := by
    apply sum_eq_single i
    · intro j _ hji
      simp [hD.2.2 i j (Ne.symm hji)]
    · simp
  unfold sumEntries
  simp_rw [diag]
  rw [← Complex.re_sum]
  change D.trace.re = 1
  rw [hD.2.1, Complex.one_re]

private theorem entries_nonneg {n : ℕ} {M : Mat n} (hM : M.PosSemidef) :
    0 ≤ sumEntries M := by
  have h := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg (fun _ => 1))).1
  simpa [sumEntries, Matrix.mulVec, dotProduct, Complex.re_sum] using h

private theorem entries_le_trace {n : ℕ} {M : Mat n} (hM : M.PosSemidef) :
    sumEntries M ≤ (n : ℝ) * M.trace.re := by
  have pair (i j : Fin n) : 0 ≤ (M i i).re - (M i j).re - ((M j i).re - (M j j).re) := by
    let e (i : Fin n) : Fin n → ℂ := Pi.single i 1
    have h := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg (e i - e j))).1
    simp [e, star_sub, Pi.star_single, mulVec_sub,
      sub_dotProduct, dotProduct_sub, single_dotProduct, Complex.sub_re] at h
    linarith
  have h := sum_nonneg (s := (univ : Finset (Fin n))) (fun i _ =>
    sum_nonneg (s := (univ : Finset (Fin n))) (fun j _ => pair i j))
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [sum_comm (f := fun i j : Fin n => (M j i).re)] at h
  rw [← mul_sum] at h
  change 0 ≤ (n : ℝ) * (∑ i, (M i i).re) - sumEntries M -
    (sumEntries M - (n : ℝ) * (∑ i, (M i i).re)) at h
  rw [← Complex.re_sum] at h
  change 0 ≤ (n : ℝ) * M.trace.re - sumEntries M -
    (sumEntries M - (n : ℝ) * M.trace.re) at h
  linarith

theorem costs_bdd_below {n : ℕ} (A : Mat n) : BddBelow (costs n A) := by
  refine ⟨0, ?_⟩
  rintro v ⟨D, P, N, hD, hP, hN, eq, rfl⟩
  exact (Complex.nonneg_iff.mp (hP.add hN).trace_nonneg).1

noncomputable def uniform (n : ℕ) : Mat n :=
  (n : ℝ)⁻¹ • Matrix.vecMulVec (fun _ => 1) (fun _ => 1)

private theorem uniform_psd (n : ℕ) : (uniform n).PosSemidef := by
  have h : (vecMulVec (fun _ : Fin n => (1 : ℂ)) (fun _ : Fin n => (1 : ℂ))).PosSemidef := by
    have hs : star (fun _ : Fin n => (1 : ℂ)) = fun _ => 1 := by
      funext i
      simp
    nth_rw 2 [← hs]
    exact posSemidef_vecMulVec_self_star (fun _ : Fin n => (1 : ℂ))
  exact h.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

theorem uniform_apply (n : ℕ) (i j : Fin n) :
    uniform n i j = (n : ℂ)⁻¹ := by
  simp [uniform, Complex.real_smul, Matrix.vecMulVec, Matrix.smul_apply]

private theorem uniform_trace {n : ℕ} (hn : 0 < n) : (uniform n).trace = 1 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [Matrix.trace, Matrix.diag_apply, uniform_apply, hn']

private theorem uniform_sum {n : ℕ} (hn : 0 < n) : sumEntries (uniform n) = n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [sumEntries, uniform_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, hn']

private theorem uniform_feasible {n : ℕ} (hn : 0 < n) :
    (costs n (uniform n)).Nonempty := by
  let D : Mat n := diagonal (fun _ => (n : ℂ)⁻¹)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have psd : D.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ (n : ℂ)⁻¹
    rw [Complex.nonneg_iff]
    simp [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  refine ⟨_, D, uniform n, D, ⟨psd, ?_, ?_⟩, uniform_psd n, psd, rfl, rfl⟩
  · simp [D, trace_diagonal, hn']
  · intro i j hij
    simp [D, diagonal_apply_ne _ hij]

theorem uniform_lower {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) * ((n : ℝ) - 1) / n ≤ coherence n (uniform n) := by
  apply le_csInf (uniform_feasible hn)
  rintro v ⟨D,P,N,hD,hP,hN,eq,rfl⟩
  have hs := congrArg sumEntries eq
  rw [sumEntries_sub, sumEntries_sub, uniform_sum hn, sumEntries_diagonal hD] at hs
  have he := entries_le_trace hP
  have hn0 := entries_nonneg hN
  have ht := congrArg (fun A : Mat n => A.trace.re) eq
  simp only [trace_sub, Complex.sub_re, uniform_trace hn, hD.2.1, sub_self, Complex.zero_re] at ht
  rw [trace_add, Complex.add_re]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_iff₀ hnR).mpr
  have scaled := congrArg (fun x : ℝ => (n : ℝ) * x) ht
  simp only [mul_sub, mul_zero] at scaled
  rw [add_mul, mul_comm _ (n : ℝ), mul_comm N.trace.re (n : ℝ)]
  linarith

end CoherenceBounds

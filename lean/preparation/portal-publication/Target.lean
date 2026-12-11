import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 3 < n),
    let first : Fin n := ⟨0, Nat.lt_trans (Nat.succ_pos 2) hn⟩
    let spectra : Set (Fin n → ℂ) :=
      {x | x first = 1 ∧
        ∃ A : Matrix (Fin n) (Fin n) ℝ,
          (∀ i j, 0 ≤ A i j) ∧
          (∀ i, Finset.univ.sum (fun j : Fin n => A i j) = 1) ∧
          Matrix.charpoly (Matrix.of (fun i j : Fin n => (A i j : ℂ))) =
            Finset.univ.prod (fun i : Fin n => Polynomial.X - Polynomial.C (x i))}
    ∀ x ∈ frontier spectra,
      x ∈ spectra ∧
        ∀ α : ℝ, 1 < α →
          (fun i : Fin n => if i = first then (1 : ℂ) else (α : ℂ) * x i) ∉ spectra

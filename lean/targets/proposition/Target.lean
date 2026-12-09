import Mathlib

open scoped BigOperators

/-- The atom tuple indexed from zero to k. -/
def NarayanCatenary.generators (a h d k : ℕ) (i : Fin (k + 1)) : ℕ :=
  if i = 0 then a else a * h + i.val * d

/-- All atom factorizations of n in the given coordinates. -/
def NarayanCatenary.Z {p : ℕ} (g : Fin p → ℕ) (n : ℕ) : Set (Fin p → ℕ) :=
  {z | ∑ i, z i * g i = n}

/-- The larger length after removing the common part of two factorizations. -/
def NarayanCatenary.distance {p : ℕ} (z w : Fin p → ℕ) : ℕ :=
  max (∑ i, (z i - min (z i) (w i))) (∑ i, (w i - min (z i) (w i)))

/-- A finite chain of steps of distance at most B within the fiber at n. -/
def NarayanCatenary.Chain {p : ℕ} (g : Fin p → ℕ) (n B : ℕ)
    (z w : NarayanCatenary.Z g n) : Prop :=
  Relation.ReflTransGen
    (fun u v : NarayanCatenary.Z g n => NarayanCatenary.distance u.val v.val ≤ B) z w

/-- The elementwise catenary degrees of all represented n. -/
def NarayanCatenary.catenarySpectrum {p : ℕ} (g : Fin p → ℕ) : Set ℕ :=
  {N | ∃ n : ℕ, (NarayanCatenary.Z g n).Nonempty ∧
    IsLeast {B | ∀ z w : NarayanCatenary.Z g n, NarayanCatenary.Chain g n B z w} N}

/-- The ceiling term in Conjecture 18.2. -/
def NarayanCatenary.ceilParameter (a k : ℕ) : ℕ :=
  (a - k) ⌈/⌉ (k - 1)

/-- Narayan's Conjecture 18.2, arXiv:2610.02495v1, p. 22. -/
def wishpool_target_prop : Prop :=
  ∀ a h d k : ℕ, 0 < d → a.Coprime d → 1 < k → k < a → 1 < h →
    NarayanCatenary.ceilParameter a k + h + d ∈
      NarayanCatenary.catenarySpectrum (NarayanCatenary.generators a h d k)

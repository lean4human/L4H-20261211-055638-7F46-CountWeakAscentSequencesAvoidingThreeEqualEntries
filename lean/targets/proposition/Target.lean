import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let count : ℕ → ℕ → List ℕ → ℕ :=
    Nat.rec
      (motive := fun _ => ℕ → List ℕ → ℕ)
      (fun _ _ => 1)
      (fun _ previous cut capacities =>
        (Finset.range capacities.length).sum (fun j =>
          let updated :=
            capacities.take j ++
              (if capacities.getD j 0 = 2 then [1] else []) ++
              capacities.drop (j + 1) ++
              (if cut ≤ j then [2] else [])
          previous j updated))
  let enumeration : ℕ → ℕ := fun n =>
    match n with
    | 0 => 1
    | Nat.succ m => count m 0 [1, 2]
  let weakAscent (n : ℕ) (x : Fin n → Fin n) : Prop :=
    (∀ i : Fin n, i.val = 0 → (x i).val = 0) ∧
    ∀ i : Fin n, 0 < i.val →
      (x i).val ≤ 1 + ((Finset.univ : Finset (Fin n)).filter (fun j =>
        ∃ k : Fin n, k.val = j.val + 1 ∧ k < i ∧ x j ≤ x k)).card
  let avoidsThreeEqual (n : ℕ) (x : Fin n → Fin n) : Prop :=
    ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ x i = x j ∧ x j = x k
  exact ∀ n : ℕ,
    ((Finset.univ : Finset (Fin n → Fin n)).filter
      (fun x => weakAscent n x ∧ avoidsThreeEqual n x)).card = enumeration n

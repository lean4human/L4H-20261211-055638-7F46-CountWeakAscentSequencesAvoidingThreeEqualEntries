import Mathlib
import Target

open Classical

def W746.asc : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a ≤ b then 1 else 0) + W746.asc (b :: t)

def W746.Good (l : List ℕ) : Prop :=
  l.headD 0 = 0 ∧
  (∀ i, 0 < i → i < l.length → l.getD i 0 ≤ 1 + W746.asc (l.take i)) ∧
  (∀ v, l.count v ≤ 2)

noncomputable def W746.words (n : ℕ) : Finset (List ℕ) :=
  Finset.univ.image (fun x : Fin n → Fin n => List.ofFn (fun i => (x i).val))

noncomputable def W746.ext (w : List ℕ) (r : ℕ) : Finset (List ℕ) :=
  ((W746.words (w.length + r)).filter W746.Good).filter (fun u => w <+: u)

def W746.H (w : List ℕ) : ℕ := 1 + W746.asc w

def W746.avail (w : List ℕ) : List ℕ :=
  (List.range (W746.H w + 1)).filter (fun v => decide (w.count v < 2))

def W746.caps (w : List ℕ) : List ℕ :=
  (W746.avail w).map (fun v => 2 - w.count v)

def W746.cut (w : List ℕ) : ℕ :=
  ((W746.avail w).filter (fun v => decide (v < w.getLastD 0))).length

def W746.upd (cut : ℕ) (caps : List ℕ) (j : ℕ) : List ℕ :=
  caps.take j ++ (if caps.getD j 0 = 2 then [1] else []) ++ caps.drop (j + 1) ++
    (if cut ≤ j then [2] else [])

def W746.F : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 1
  | r + 1, cut, caps =>
    ∑ j ∈ Finset.range caps.length, W746.F r j (W746.upd cut caps j)

theorem W746.getD_eq {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem W746.headD_eq {l : List ℕ} (h : 0 < l.length) : l.headD 0 = l[0] := by
  cases l with
  | nil => simp at h
  | cons a t => rfl

theorem W746.count_eq_card (l : List ℕ) (v : ℕ) :
    l.count v = ((Finset.range l.length).filter (fun i => l.getD i 0 = v)).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter]
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    have hs : ∀ i ∈ Finset.range t.length,
        (if (a :: t).getD (i + 1) 0 = v then 1 else 0) = (if t.getD i 0 = v then 1 else 0) := by
      intro i _; rfl
    rw [Finset.sum_congr rfl hs]
    simp only [List.getD_cons_zero]
    by_cases h : a = v <;> simp [h, beq_iff_eq]

theorem W746.count_le_two_iff (l : List ℕ) :
    (∀ v, l.count v ≤ 2) ↔
      ¬ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < l.length ∧
        l.getD i 0 = l.getD j 0 ∧ l.getD j 0 = l.getD k 0 := by
  constructor
  · rintro hc ⟨i, j, k, hij, hjk, hk, e1, e2⟩
    have hv := hc (l.getD k 0)
    rw [W746.count_eq_card] at hv
    have hsub : ({i, j, k} : Finset ℕ) ⊆
        (Finset.range l.length).filter (fun t => l.getD t 0 = l.getD k 0) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      simp only [Finset.mem_filter, Finset.mem_range]
      rcases ht with rfl | rfl | rfl
      · exact ⟨by omega, e1.trans e2⟩
      · exact ⟨by omega, e2⟩
      · exact ⟨hk, rfl⟩
    have hcard := Finset.card_le_card hsub
    have h3 : ({i, j, k} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_singleton]
    omega
  · intro h v
    by_contra hlt
    push Not at hlt
    set s := (Finset.range l.length).filter (fun t => l.getD t 0 = v) with hs
    have hcard : 3 ≤ s.card := by rw [← W746.count_eq_card]; omega
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp htcard
    have hmem : ∀ x ∈ ({a, b, c} : Finset ℕ), x < l.length ∧ l.getD x 0 = v := by
      intro x hx
      have := hts hx
      simpa [hs, Finset.mem_filter, Finset.mem_range] using this
    have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    apply h
    rcases lt_trichotomy a b with h1 | h1 | h1
    · rcases lt_trichotomy b c with h2 | h2 | h2
      · exact ⟨a, b, c, h1, h2, hc.1, ha.2.trans hb.2.symm, hb.2.trans hc.2.symm⟩
      · exact absurd h2 hbc
      · rcases lt_trichotomy a c with h3 | h3 | h3
        · exact ⟨a, c, b, h3, h2, hb.1, ha.2.trans hc.2.symm, hc.2.trans hb.2.symm⟩
        · exact absurd h3 hac
        · exact ⟨c, a, b, h3, h1, hb.1, hc.2.trans ha.2.symm, ha.2.trans hb.2.symm⟩
    · exact absurd h1 hab
    · rcases lt_trichotomy a c with h2 | h2 | h2
      · exact ⟨b, a, c, h1, h2, hc.1, hb.2.trans ha.2.symm, ha.2.trans hc.2.symm⟩
      · exact absurd h2 hac
      · rcases lt_trichotomy b c with h3 | h3 | h3
        · exact ⟨b, c, a, h3, h2, ha.1, hb.2.trans hc.2.symm, hc.2.trans ha.2.symm⟩
        · exact absurd h3 hbc
        · exact ⟨c, b, a, h3, h1, ha.1, hc.2.trans hb.2.symm, hb.2.trans ha.2.symm⟩

theorem W746.asc_concat : ∀ (l : List ℕ) (b : ℕ),
    W746.asc (l ++ [b]) = W746.asc l + (if l = [] then 0 else if l.getLastD 0 ≤ b then 1 else 0)
  | [], b => by simp [W746.asc]
  | [a], b => by
    by_cases h : a ≤ b <;> simp [W746.asc, h, List.getLastD]
  | a :: c :: t, b => by
    have ih := W746.asc_concat (c :: t) b
    have hl : (a :: c :: t).getLastD 0 = (c :: t).getLastD 0 := by
      simp [List.getLastD_cons]
    simp only [List.cons_append]
    rw [show W746.asc (a :: c :: (t ++ [b])) =
        (if a ≤ c then 1 else 0) + W746.asc (c :: (t ++ [b])) from rfl]
    rw [show c :: (t ++ [b]) = (c :: t) ++ [b] from rfl, ih]
    rw [show W746.asc (a :: c :: t) = (if a ≤ c then 1 else 0) + W746.asc (c :: t) from rfl]
    simp [hl]
    omega

theorem W746.asc_le : ∀ (l : List ℕ), W746.asc l ≤ l.length
  | [] => by simp [W746.asc]
  | [_] => by simp [W746.asc]
  | a :: b :: t => by
    have ih := W746.asc_le (b :: t)
    simp only [W746.asc, List.length_cons] at *
    split_ifs <;> omega

theorem W746.take_succ_of_prefix {w u : List ℕ} (hp : w <+: u) (hlt : w.length < u.length) :
    u.take (w.length + 1) = w ++ [u.getD w.length 0] := by
  obtain ⟨t, rfl⟩ := hp
  have ht : 0 < t.length := by simp at hlt; omega
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  congr 1
  rw [W746.getD_eq hlt]
  simp only [List.getElem_append_right (le_refl _)]
  cases t with
  | nil => simp at ht
  | cons a s => simp

theorem W746.getD_of_prefix {w u : List ℕ} (hp : w <+: u) {i : ℕ} (hi : i < w.length) :
    u.getD i 0 = w.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [W746.getD_eq (by simp; omega), W746.getD_eq hi, List.getElem_append_left]

theorem W746.take_take_prefix {w u : List ℕ} (hp : w <+: u) {i : ℕ} (hi : i ≤ w.length) :
    u.take i = w.take i := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.take_append_of_le_length hi]

theorem W746.getD_append_left {w t : List ℕ} {i : ℕ} (hi : i < w.length) :
    (w ++ t).getD i 0 = w.getD i 0 := by
  rw [W746.getD_eq (by simp; omega), W746.getD_eq hi, List.getElem_append_left]

theorem W746.getD_append_singleton (w : List ℕ) (v : ℕ) : (w ++ [v]).getD w.length 0 = v := by
  simp [List.getD_eq_getElem?_getD]

theorem W746.getD_append_singleton_zero {w : List ℕ} (v : ℕ) (hw : 0 < w.length) :
    (w ++ [v]).getD 0 0 = w.getD 0 0 := W746.getD_append_left hw
theorem W746.prefix_of_good_append {w : List ℕ} {v : ℕ} (hg : W746.Good (w ++ [v])) :
    W746.Good w := by
  obtain ⟨h0, hstep, hcnt⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · by_cases hw : w = []
    · simp [hw]
    · have hwlen : 0 < w.length := List.length_pos_iff.mpr hw
      have e1 := W746.headD_eq (l := w ++ [v]) (by simp)
      have e2 := W746.headD_eq hwlen
      have e3 : (w ++ [v])[0] = w[0]'(hwlen) := List.getElem_append_left hwlen
      omega
  · intro i hi0 hi
    have := hstep i hi0 (by simp; omega)
    rw [List.take_append_of_le_length (by omega), W746.getD_append_left hi] at this
    exact this
  · intro x
    have := hcnt x
    rw [List.count_append] at this
    omega

theorem W746.good_append_iff {w : List ℕ} (hw : w ≠ []) (hg : W746.Good w) (v : ℕ) :
    W746.Good (w ++ [v]) ↔ v ∈ W746.avail w := by
  have hwlen : 0 < w.length := List.length_pos_iff.mpr hw
  constructor
  · rintro ⟨h0, hstep, hcnt⟩
    have hb := hstep w.length hwlen (by simp)
    rw [List.take_left, W746.getD_append_singleton] at hb
    have hc := hcnt v
    rw [List.count_append] at hc
    simp at hc
    simp only [W746.avail, List.mem_filter, List.mem_range, decide_eq_true_eq, W746.H]
    omega
  · intro hv
    simp only [W746.avail, List.mem_filter, List.mem_range, decide_eq_true_eq, W746.H] at hv
    obtain ⟨h0, hstep, hcnt⟩ := hg
    refine ⟨?_, ?_, ?_⟩
    · have e1 := W746.headD_eq (l := w ++ [v]) (by simp)
      have e2 := W746.headD_eq hwlen
      have e3 : (w ++ [v])[0]'(by simp) = w[0]'(hwlen) := List.getElem_append_left hwlen
      omega
    · intro i hi0 hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < w.length
      · have := hstep i hi0 hil
        rw [List.take_append_of_le_length (by omega), W746.getD_append_left hil]
        exact this
      · have hie : i = w.length := by omega
        subst hie
        rw [List.take_left, W746.getD_append_singleton]
        omega
    · intro x
      rw [List.count_append]
      by_cases hx : x = v
      · subst hx
        simp
        omega
      · have hx2 : [v].count x = 0 := by simp [Ne.symm hx]
        have := hcnt x
        omega

theorem W746.avail_sorted (w : List ℕ) : (W746.avail w).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem W746.avail_nodup (w : List ℕ) : (W746.avail w).Nodup :=
  (W746.avail_sorted w).imp (fun h => Nat.ne_of_lt h)

theorem W746.filter_lt_length {l : List ℕ} (hs : l.Pairwise (· < ·)) {j : ℕ} (hj : j < l.length) :
    (l.filter (fun v => decide (v < l.getD j 0))).length = j := by
  rw [W746.getD_eq hj]
  have hsplit : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hp := hs
  rw [hsplit] at hp
  rw [List.pairwise_append] at hp
  obtain ⟨_, hrest, hcross⟩ := hp
  rw [List.pairwise_cons] at hrest
  have h1 : (l.take j).filter (fun v => decide (v < l[j])) = l.take j := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp only [decide_eq_true_eq]
    exact hcross x hx l[j] (List.mem_cons_self)
  have h2 : (l[j] :: l.drop (j + 1)).filter (fun v => decide (v < l[j])) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [decide_eq_true_eq, not_lt]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_refl _
    · exact le_of_lt (hrest.1 x hx)
  have key : (l.filter (fun v => decide (v < l[j]))) =
      (l.take j ++ l[j] :: l.drop (j + 1)).filter (fun v => decide (v < l[j])) := by
    rw [← hsplit]
  rw [key, List.filter_append, h1, h2]
  simp [List.length_take, hj.le]

theorem W746.dropWhile_ge {l : List ℕ} (hs : l.Pairwise (· < ·)) (a : ℕ) :
    ∀ x ∈ l.dropWhile (fun v => decide (v < a)), a ≤ x := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.pairwise_cons] at hs
    by_cases hb : b < a
    · rw [List.dropWhile_cons_of_pos (by simp [hb])]
      exact ih hs.2
    · rw [List.dropWhile_cons_of_neg (by simp [hb])]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hs.1 x hx
        omega

theorem W746.filter_lt_eq_takeWhile {l : List ℕ} (hs : l.Pairwise (· < ·)) (a : ℕ) :
    l.filter (fun v => decide (v < a)) = l.takeWhile (fun v => decide (v < a)) := by
  conv_lhs => rw [← List.takeWhile_append_dropWhile (p := fun v => decide (v < a)) (l := l)]
  rw [List.filter_append]
  have h1 : (l.takeWhile (fun v => decide (v < a))).filter (fun v => decide (v < a)) =
      l.takeWhile (fun v => decide (v < a)) := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using List.mem_takeWhile_imp hx
  have h2 : (l.dropWhile (fun v => decide (v < a))).filter (fun v => decide (v < a)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have := W746.dropWhile_ge hs a x hx
    simp
    omega
  rw [h1, h2, List.append_nil]

theorem W746.idx_lt_iff {l : List ℕ} (hs : l.Pairwise (· < ·)) {j : ℕ} (hj : j < l.length) (a : ℕ) :
    l[j] < a ↔ j < (l.filter (fun v => decide (v < a))).length := by
  rw [W746.filter_lt_eq_takeWhile hs a]
  set p := l.takeWhile (fun v => decide (v < a)) with hp
  have hsplit : l = p ++ l.dropWhile (fun v => decide (v < a)) :=
    (List.takeWhile_append_dropWhile).symm
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hmem : l[j] ∈ l.dropWhile (fun v => decide (v < a)) := by
      have hj' : l[j] = (p ++ l.dropWhile (fun v => decide (v < a)))[j]'(by rw [← hsplit]; exact hj) := by
        simp only [← hsplit]
      rw [hj', List.getElem_append_right hge]
      exact List.getElem_mem _
    have := W746.dropWhile_ge hs a _ hmem
    omega
  · intro hlt
    have hmem : l[j] ∈ p := by
      have hj' : l[j] = (p ++ l.dropWhile (fun v => decide (v < a)))[j]'(by rw [← hsplit]; exact hj) := by
        simp only [← hsplit]
      rw [hj', List.getElem_append_left hlt]
      exact List.getElem_mem _
    have := List.mem_takeWhile_imp hmem
    simpa using this

theorem W746.getLastD_append_singleton (w : List ℕ) (v : ℕ) : (w ++ [v]).getLastD 0 = v := by
  simp [List.getLastD_eq_getLast?, List.getLast?_concat]

theorem W746.getLastD_mem {w : List ℕ} (hw : w ≠ []) : w.getLastD 0 ∈ w := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hw]
  exact List.getLast_mem hw

theorem W746.H_append {w : List ℕ} (hw : w ≠ []) (v : ℕ) :
    W746.H (w ++ [v]) = W746.H w + (if w.getLastD 0 ≤ v then 1 else 0) := by
  simp only [W746.H, W746.asc_concat, hw, if_false]
  omega

theorem W746.asc_prefix : ∀ (u : List ℕ) (v : ℕ), W746.asc u ≤ W746.asc (u ++ [v]) := by
  intro u v
  rw [W746.asc_concat]
  omega

theorem W746.entry_le_H : ∀ (w : List ℕ), W746.Good w → ∀ i, i < w.length → w.getD i 0 ≤ W746.H w := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _ i hi; simp at hi
  | append_singleton u v ih =>
    intro hg i hi
    have hgu := W746.prefix_of_good_append hg
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hu : u = []
    · subst hu
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      have h0 := hg.1
      simp only [List.nil_append] at h0 ⊢
      have e : ([v] : List ℕ).getD 0 0 = [v].headD 0 := rfl
      rw [e, h0]
      simp [W746.H]
    · have hupos : 0 < u.length := List.length_pos_iff.mpr hu
      have hv : v ∈ W746.avail u := (W746.good_append_iff hu hgu v).mp hg
      simp only [W746.avail, List.mem_filter, List.mem_range, decide_eq_true_eq, W746.H] at hv
      have hmono := W746.asc_prefix u v
      by_cases hiu : i < u.length
      · rw [W746.getD_append_left hiu]
        have := ih hgu i hiu
        unfold W746.H at *
        omega
      · have hie : i = u.length := by omega
        subst hie
        rw [W746.getD_append_singleton]
        unfold W746.H at *
        omega

theorem W746.erase_eq_filter : ∀ (l : List ℕ), l.Nodup → ∀ v, l.erase v = l.filter (fun x => decide (x ≠ v))
  | [], _, v => rfl
  | b :: t, hnd, v => by
    rw [List.nodup_cons] at hnd
    by_cases hb : b = v
    · subst hb
      rw [List.erase_cons_head]
      rw [List.filter_cons_of_neg (by simp)]
      symm
      apply List.filter_eq_self.mpr
      intro x hx
      simp only [decide_eq_true_eq]
      intro hxv
      exact hnd.1 (hxv ▸ hx)
    · rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hb), W746.erase_eq_filter t hnd.2 v]
      rw [List.filter_cons_of_pos (by simp [hb])]

theorem W746.count_append_singleton (w : List ℕ) (v x : ℕ) :
    (w ++ [v]).count x = w.count x + if v = x then 1 else 0 := by
  rw [List.count_append, List.count_singleton]
  simp [beq_iff_eq]

theorem W746.new_not_mem {w : List ℕ} (hg : W746.Good w) : W746.H w + 1 ∉ w := by
  intro hmem
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  have := W746.entry_le_H w hg i hi
  rw [W746.getD_eq hi, he] at this
  omega

theorem W746.avail_append {w : List ℕ} (hw : w ≠ []) (hg : W746.Good w) {v : ℕ}
    (hv : v ∈ W746.avail w) :
    W746.avail (w ++ [v]) =
      (if w.count v = 0 then W746.avail w else (W746.avail w).erase v) ++
        (if w.getLastD 0 ≤ v then [W746.H w + 1] else []) := by
  have hvH : v ≤ W746.H w := by
    simp only [W746.avail, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
    omega
  have hvc : w.count v < 2 := by
    simp only [W746.avail, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
    exact hv.2
  have hnd := W746.avail_nodup w
  have hkeep : ∀ x, decide ((w ++ [v]).count x < 2) =
      (decide (w.count x < 2) && (if w.count v = 0 then true else decide (x ≠ v))) := by
    intro x
    rw [W746.count_append_singleton]
    by_cases h0 : w.count v = 0
    · simp only [h0, if_true, Bool.and_true]
      by_cases hxv : v = x
      · subst hxv; simp [h0]
      · simp [hxv]
    · simp only [h0, if_false]
      by_cases hxv : v = x
      · subst hxv; simp; omega
      · simp [hxv, Ne.symm hxv]
  have hbase : (List.range (W746.H w + 1)).filter (fun x => decide ((w ++ [v]).count x < 2)) =
      if w.count v = 0 then W746.avail w else (W746.avail w).erase v := by
    simp_rw [hkeep]
    rw [← List.filter_filter, List.filter_comm]
    by_cases h0 : w.count v = 0
    · simp only [h0, if_true, Bool.and_true]
      exact List.filter_eq_self.mpr (fun x _ => rfl)
    · simp only [h0, if_false]
      rw [W746.erase_eq_filter _ hnd]
      rfl
  unfold W746.avail at hbase ⊢
  rw [W746.H_append hw]
  by_cases hlast : w.getLastD 0 ≤ v
  · rw [if_pos hlast, if_pos hlast]
    have hr : List.range (W746.H w + 1 + 1) = List.range (W746.H w + 1) ++ [W746.H w + 1] :=
      List.range_succ
    rw [hr, List.filter_append]
    have hnew : ([W746.H w + 1].filter (fun x => decide ((w ++ [v]).count x < 2))) =
        [W746.H w + 1] := by
      have hc : (w ++ [v]).count (W746.H w + 1) = 0 := by
        rw [W746.count_append_singleton]
        have h1 : W746.H w + 1 ∉ w := W746.new_not_mem hg
        rw [List.count_eq_zero_of_not_mem h1]
        have hne : v ≠ W746.H w + 1 := by omega
        have hcs : [v].count (W746.H w + 1) = 0 := by
          rw [List.count_singleton]
          simp [hne]
        split_ifs <;> omega
      rw [List.filter_cons_of_pos (by simp [hc])]
      rfl
    rw [hnew, hbase]
  · rw [if_neg hlast, if_neg hlast, Nat.add_zero, List.append_nil]
    exact hbase

theorem W746.caps_eq_map (w : List ℕ) :
    W746.caps w = (W746.avail w).map (fun x => if w.count x = 0 then 2 else 1) := by
  unfold W746.caps
  apply List.map_congr_left
  intro x hx
  simp only [W746.avail, List.mem_filter, decide_eq_true_eq] at hx
  split_ifs <;> omega

theorem W746.getD_map (f : ℕ → ℕ) (l : List ℕ) (j : ℕ) (hj : j < l.length) :
    (l.map f).getD j 0 = f (l.getD j 0) := by
  rw [W746.getD_eq (by simpa using hj), W746.getD_eq hj, List.getElem_map]

theorem W746.cut_le_iff {w : List ℕ} {j : ℕ} (hj : j < (W746.avail w).length) :
    W746.cut w ≤ j ↔ w.getLastD 0 ≤ (W746.avail w).getD j 0 := by
  unfold W746.cut
  rw [W746.getD_eq hj]
  have := W746.idx_lt_iff (W746.avail_sorted w) hj (w.getLastD 0)
  omega

theorem W746.getD_erase_nth {l : List ℕ} (hnd : l.Nodup) {j : ℕ} (hj : j < l.length) :
    l.erase (l.getD j 0) = l.take j ++ l.drop (j + 1) := by
  rw [W746.erase_eq_filter _ hnd, W746.getD_eq hj]
  have hsplit : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have key : l.filter (fun x => decide (x ≠ l[j])) =
      (l.take j ++ l[j] :: l.drop (j + 1)).filter (fun x => decide (x ≠ l[j])) := by rw [← hsplit]
  rw [key, List.filter_append, List.filter_cons_of_neg (by simp)]
  have hnd' := hnd
  rw [hsplit, List.nodup_append] at hnd'
  have h1 : (l.take j).filter (fun x => decide (x ≠ l[j])) = l.take j := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp only [decide_eq_true_eq]
    intro hxe
    have hm : l[j] ∈ l[j] :: l.drop (j + 1) := List.mem_cons_self
    exact hnd'.2.2 x hx l[j] hm hxe
  have h2 : (l.drop (j + 1)).filter (fun x => decide (x ≠ l[j])) = l.drop (j + 1) := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp only [decide_eq_true_eq]
    intro hxe
    have hnd2 := hnd'.2.1
    rw [List.nodup_cons] at hnd2
    exact hnd2.1 (hxe ▸ hx)
  rw [h1, h2]

theorem W746.map_ite_count {w : List ℕ} (v : ℕ) (l : List ℕ) :
    l.map (fun x => if (w ++ [v]).count x = 0 then 2 else 1) =
      l.map (fun x => if x = v then 1 else if w.count x = 0 then 2 else 1) := by
  apply List.map_congr_left
  intro x _
  rw [W746.count_append_singleton]
  by_cases hxv : x = v
  · subst hxv; simp
  · simp [hxv, Ne.symm hxv]

theorem W746.caps_append {w : List ℕ} (hw : w ≠ []) (hg : W746.Good w) {j : ℕ}
    (hj : j < (W746.avail w).length) :
    W746.caps (w ++ [(W746.avail w).getD j 0]) =
      W746.upd (W746.cut w) (W746.caps w) j := by
  have hnd := W746.avail_nodup w
  generalize hA : W746.avail w = A at *
  generalize hvdef : A.getD j 0 = v at *
  have hjA : j < A.length := hj
  have hv : v ∈ A := by rw [← hvdef, W746.getD_eq hjA]; exact List.getElem_mem hjA
  have hAj : A = A.take j ++ v :: A.drop (j + 1) := by
    rw [← hvdef, W746.getD_eq hjA, ← List.drop_eq_getElem_cons hjA, List.take_append_drop]
  have hmaptk : ∀ (f : ℕ → ℕ), (A.map f).take j = (A.take j).map f := by
    intro f; rw [List.map_take]
  have hmapdr : ∀ (f : ℕ → ℕ), (A.map f).drop (j + 1) = (A.drop (j + 1)).map f := by
    intro f; rw [List.map_drop]
  have hnotake : v ∉ A.take j := by
    intro hm
    have hnd' := hnd
    rw [hAj, List.nodup_append] at hnd'
    exact hnd'.2.2 v hm v List.mem_cons_self rfl
  have hnodrop : v ∉ A.drop (j + 1) := by
    intro hm
    have hnd' := hnd
    rw [hAj] at hnd'
    simp only [List.nodup_append, List.nodup_cons] at hnd'
    exact hnd'.2.1.1 hm
  have hpiece : ∀ l : List ℕ, v ∉ l →
      l.map (fun x => if x = v then 1 else if w.count x = 0 then 2 else 1) =
      l.map (fun x => if w.count x = 0 then 2 else 1) := by
    intro l hl
    apply List.map_congr_left
    intro x hx
    have hxv : x ≠ v := fun h => hl (h ▸ hx)
    simp [hxv]
  have hj0 : j < (W746.avail w).length := by rw [hA]; exact hj
  have hcut := W746.cut_le_iff (w := w) hj0
  rw [hA] at hcut
  rw [hvdef] at hcut
  have hvH : v ≤ W746.H w := by
    have := hv
    rw [← hA] at this
    simp only [W746.avail, List.mem_filter, List.mem_range, decide_eq_true_eq] at this
    omega
  unfold W746.upd
  rw [W746.caps_eq_map, W746.caps_eq_map, W746.avail_append hw hg (show v ∈ W746.avail w by rw [hA]; exact hv), hA, List.map_append,
    W746.map_ite_count]
  -- new entry
  have hnew : (if w.getLastD 0 ≤ v then [W746.H w + 1] else []).map
      (fun x => if (w ++ [v]).count x = 0 then 2 else 1) =
      (if W746.cut w ≤ j then [2] else []) := by
    by_cases hl : w.getLastD 0 ≤ v
    · rw [if_pos hl, if_pos (hcut.mpr hl)]
      have hc : (w ++ [v]).count (W746.H w + 1) = 0 := by
        rw [W746.count_append_singleton, List.count_eq_zero_of_not_mem (W746.new_not_mem hg)]
        have hne : v ≠ W746.H w + 1 := by omega
        have hcs : [v].count (W746.H w + 1) = 0 := by
          rw [List.count_singleton]; simp [hne]
        split_ifs <;> omega
      simp only [List.map_cons, List.map_nil, hc, if_true]
    · rw [if_neg hl, if_neg (fun h => hl (hcut.mp h))]
      rfl
  rw [hnew]
  have hcapj : (List.map (fun x => if w.count x = 0 then 2 else 1) A).getD j 0 =
      if w.count v = 0 then 2 else 1 := by
    rw [W746.getD_map _ _ _ hjA, hvdef]
  rw [hcapj]
  by_cases h0 : w.count v = 0
  · rw [if_pos h0, if_pos h0]
    have hsplitmap : A.map (fun x => if x = v then 1 else if w.count x = 0 then 2 else 1) =
        (A.take j).map (fun x => if w.count x = 0 then 2 else 1) ++ [1] ++
        (A.drop (j + 1)).map (fun x => if w.count x = 0 then 2 else 1) := by
      conv_lhs => rw [hAj]
      rw [List.map_append, List.map_cons, hpiece _ hnotake, hpiece _ hnodrop]
      simp
    rw [hsplitmap, hmaptk, hmapdr]
    simp
  · rw [if_neg h0, if_neg h0]
    rw [← hvdef, W746.getD_erase_nth hnd hjA, hvdef]
    rw [hpiece _ (by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hnotake hm
      · exact hnodrop hm)]
    rw [List.map_append, hmaptk, hmapdr]
    simp

theorem W746.sorted_append_gt {l : List ℕ} {c : ℕ} (hs : l.Pairwise (· < ·))
    (hc : ∀ x ∈ l, x < c) : (l ++ [c]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hs, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  exact hc a ha

theorem W746.filter_lt_append_gt {l : List ℕ} {c a : ℕ} (hca : a ≤ c) :
    (l ++ [c]).filter (fun x => decide (x < a)) = l.filter (fun x => decide (x < a)) := by
  rw [List.filter_append]
  have : [c].filter (fun x => decide (x < a)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp
    omega
  rw [this, List.append_nil]

theorem W746.avail_lt_new (w : List ℕ) : ∀ x ∈ W746.avail w, x < W746.H w + 1 := by
  intro x hx
  simp only [W746.avail, List.mem_filter, List.mem_range] at hx
  exact hx.1

theorem W746.cut_append {w : List ℕ} (hw : w ≠ []) (hg : W746.Good w) {j : ℕ}
    (hj : j < (W746.avail w).length) :
    W746.cut (w ++ [(W746.avail w).getD j 0]) = j := by
  have hnd := W746.avail_nodup w
  generalize hA : W746.avail w = A at *
  generalize hvdef : A.getD j 0 = v at *
  have hjA : j < A.length := hj
  have hv : v ∈ W746.avail w := by
    rw [hA, ← hvdef, W746.getD_eq hjA]; exact List.getElem_mem hjA
  have hAj : A = A.take j ++ v :: A.drop (j + 1) := by
    rw [← hvdef, W746.getD_eq hjA, ← List.drop_eq_getElem_cons hjA, List.take_append_drop]
  have hsA : A.Pairwise (· < ·) := by rw [← hA]; exact W746.avail_sorted w
  have hp := hsA
  rw [hAj] at hp
  rw [List.pairwise_append] at hp
  obtain ⟨_, hrest, hcross⟩ := hp
  rw [List.pairwise_cons] at hrest
  have htake_len : (A.take j).length = j := by simp [List.length_take]; omega
  -- elements of take are < v, elements of drop are > v
  have hlt : ∀ x ∈ A.take j, x < v := by
    intro x hx
    exact hcross x hx v List.mem_cons_self
  have hgt : ∀ x ∈ A.drop (j + 1), v < x := hrest.1
  unfold W746.cut
  rw [W746.getLastD_append_singleton, W746.avail_append hw hg hv, hA]
  -- filter of appended new value
  have hnewlt : ((if w.getLastD 0 ≤ v then [W746.H w + 1] else [])).filter
      (fun x => decide (x < v)) = [] := by
    by_cases hl : w.getLastD 0 ≤ v
    · rw [if_pos hl]
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      have : v ≤ W746.H w := by
        simp only [W746.avail, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
        omega
      simp
      omega
    · rw [if_neg hl]; rfl
  rw [List.filter_append, hnewlt, List.append_nil]
  by_cases h0 : w.count v = 0
  · rw [if_pos h0]
    have key : A.filter (fun x => decide (x < v)) =
        (A.take j ++ v :: A.drop (j + 1)).filter (fun x => decide (x < v)) := by rw [← hAj]
    rw [key, List.filter_append, List.filter_cons_of_neg (by simp)]
    have h1 : (A.take j).filter (fun x => decide (x < v)) = A.take j :=
      List.filter_eq_self.mpr (fun x hx => by simpa using hlt x hx)
    have h2 : (A.drop (j + 1)).filter (fun x => decide (x < v)) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by simp; have := hgt x hx; omega)
    rw [h1, h2]
    simp [htake_len]
  · rw [if_neg h0, ← hvdef, W746.getD_erase_nth hnd hjA, hvdef]
    rw [List.filter_append]
    have h1 : (A.take j).filter (fun x => decide (x < v)) = A.take j :=
      List.filter_eq_self.mpr (fun x hx => by simpa using hlt x hx)
    have h2 : (A.drop (j + 1)).filter (fun x => decide (x < v)) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by simp; have := hgt x hx; omega)
    rw [h1, h2]
    simp [htake_len]

theorem W746.good_singleton_zero : W746.Good [0] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi0 hi
    simp at hi
    omega
  · intro v
    rw [List.count_singleton]
    split_ifs <;> omega

theorem W746.avail_zero : W746.avail [0] = [0, 1] := by decide

theorem W746.caps_zero : W746.caps [0] = [1, 2] := by decide

theorem W746.cut_zero : W746.cut [0] = 0 := by decide

theorem W746.asc_lt_length : ∀ (l : List ℕ), l ≠ [] → W746.asc l < l.length
  | [], h => absurd rfl h
  | [_], _ => by simp [W746.asc]
  | a :: b :: t, _ => by
    have ih := W746.asc_lt_length (b :: t) (by simp)
    simp only [W746.asc, List.length_cons] at *
    split_ifs <;> omega

theorem W746.good_entry_le_index : ∀ (w : List ℕ), W746.Good w → ∀ i, i < w.length → w.getD i 0 ≤ i := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _ i hi; simp at hi
  | append_singleton u v ih =>
    intro hg i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hu : u = []
    · subst hu
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      have h0 := hg.1
      simp only [List.nil_append] at h0 ⊢
      have e : ([v] : List ℕ).getD 0 0 = [v].headD 0 := rfl
      rw [e, h0]
    · have hgu := W746.prefix_of_good_append hg
      by_cases hiu : i < u.length
      · rw [W746.getD_append_left hiu]
        exact ih hgu i hiu
      · have hie : i = u.length := by omega
        subst hie
        rw [W746.getD_append_singleton]
        have hv : v ∈ W746.avail u := (W746.good_append_iff hu hgu v).mp hg
        simp only [W746.avail, List.mem_filter, List.mem_range, decide_eq_true_eq, W746.H] at hv
        have := W746.asc_lt_length u hu
        omega

theorem W746.good_entry_lt_length {w : List ℕ} (hg : W746.Good w) {i : ℕ} (hi : i < w.length) :
    w.getD i 0 < w.length :=
  lt_of_le_of_lt (W746.good_entry_le_index w hg i hi) hi

def W746.toFun {n : ℕ} (u : List ℕ) : Fin n → Fin n :=
  fun i => ⟨u.getD i.val 0 % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem W746.ofFn_toFun {n : ℕ} {u : List ℕ} (hg : W746.Good u) (hl : u.length = n) :
    List.ofFn (fun i => (W746.toFun (n := n) u i).val) = u := by
  subst hl
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, W746.toFun]
    rw [Nat.mod_eq_of_lt (W746.good_entry_lt_length hg h2)]
    exact W746.getD_eq h2

theorem W746.words_length {n : ℕ} {u : List ℕ} (hu : u ∈ W746.words n) : u.length = n := by
  unfold W746.words at hu
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
  obtain ⟨x, rfl⟩ := hu
  simp

theorem W746.mem_words_of_good {n : ℕ} {u : List ℕ} (hlen : u.length = n) (hg : W746.Good u) :
    u ∈ W746.words n := by
  unfold W746.words
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨W746.toFun u, W746.ofFn_toFun hg hlen⟩

theorem W746.mem_ext {w : List ℕ} {r : ℕ} {u : List ℕ} :
    u ∈ W746.ext w r ↔ u.length = w.length + r ∧ W746.Good u ∧ w <+: u := by
  unfold W746.ext
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hu, hg⟩, hp⟩
    exact ⟨W746.words_length hu, hg, hp⟩
  · rintro ⟨hl, hg, hp⟩
    exact ⟨⟨W746.mem_words_of_good hl hg, hg⟩, hp⟩

theorem W746.ext_zero (w : List ℕ) (hg : W746.Good w) : (W746.ext w 0).card = 1 := by
  have hmem : w ∈ W746.ext w 0 := by
    rw [W746.mem_ext]
    exact ⟨by simp, hg, List.prefix_refl w⟩
  have hsub : ∀ u ∈ W746.ext w 0, u = w := by
    intro u hu
    rw [W746.mem_ext] at hu
    obtain ⟨hl, _, hp⟩ := hu
    simp only [Nat.add_zero] at hl
    exact (hp.eq_of_length hl.symm).symm
  rw [Finset.card_eq_one]
  exact ⟨w, Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, hsub⟩⟩

theorem W746.prefix_append_of_next {w u : List ℕ} (hp : w <+: u) (hlt : w.length < u.length) :
    w ++ [u.getD w.length 0] <+: u := by
  obtain ⟨t, rfl⟩ := hp
  have ht : 0 < t.length := by simp at hlt; omega
  refine ⟨t.tail, ?_⟩
  rw [List.append_assoc]
  congr 1
  have hv : (w ++ t).getD w.length 0 = t.getD 0 0 := by
    rw [W746.getD_eq hlt]
    simp only [List.getElem_append_right (le_refl _)]
    cases t with
    | nil => simp at ht
    | cons a s => simp
  rw [hv]
  cases t with
  | nil => simp at ht
  | cons a s => simp

theorem W746.good_of_prefix {w u : List ℕ} (hp : w <+: u) (hg : W746.Good u) (hw : w ≠ []) :
    W746.Good w := by
  -- w is a prefix; repeatedly drop last? Use induction on the difference via reverse
  obtain ⟨t, rfl⟩ := hp
  induction t using List.reverseRecOn with
  | nil => simpa using hg
  | append_singleton t b ih =>
    apply ih
    rw [← List.append_assoc] at hg
    exact W746.prefix_of_good_append hg

theorem W746.ext_succ_card {w : List ℕ} (hw : w ≠ []) (hg : W746.Good w) (r : ℕ) :
    (W746.ext w (r + 1)).card = ∑ v ∈ (W746.avail w).toFinset, (W746.ext (w ++ [v]) r).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext u
    simp only [Finset.mem_biUnion, List.mem_toFinset, W746.mem_ext]
    constructor
    · rintro ⟨hl, hgu, hp⟩
      have hlt : w.length < u.length := by omega
      refine ⟨u.getD w.length 0, ?_, ?_, hgu, W746.prefix_append_of_next hp hlt⟩
      · have hpre := W746.prefix_append_of_next hp hlt
        have hgood : W746.Good (w ++ [u.getD w.length 0]) :=
          W746.good_of_prefix hpre hgu (by simp)
        exact (W746.good_append_iff hw hg _).mp hgood
      · simp only [List.length_append, List.length_singleton]
        omega
    · rintro ⟨v, hv, hl, hgu, hp⟩
      refine ⟨?_, hgu, (List.prefix_append w [v]).trans hp⟩
      · simp only [List.length_append, List.length_singleton] at hl
        omega
  · intro a _ b _ hab
    simp only [Finset.disjoint_left, W746.mem_ext]
    rintro u ⟨_, _, hpa⟩ ⟨_, _, hpb⟩
    apply hab
    have ha := W746.getD_append_singleton w a
    have hb := W746.getD_append_singleton w b
    have h1 : u.getD w.length 0 = a := by
      rw [← ha]; exact W746.getD_of_prefix hpa (show w.length < (w ++ [a]).length by simp)
    have h2 : u.getD w.length 0 = b := by
      rw [← hb]; exact W746.getD_of_prefix hpb (show w.length < (w ++ [b]).length by simp)
    omega

theorem W746.sum_toFinset_eq_sum_range (l : List ℕ) (hnd : l.Nodup) (f : ℕ → ℕ) :
    ∑ v ∈ l.toFinset, f v = ∑ j ∈ Finset.range l.length, f (l.getD j 0) := by
  symm
  apply Finset.sum_bij (fun j _ => l.getD j 0)
  · intro j hj
    simp only [Finset.mem_range] at hj
    rw [List.mem_toFinset, W746.getD_eq hj]
    exact List.getElem_mem hj
  · intro j1 h1 j2 h2 he
    simp only [Finset.mem_range] at h1 h2
    rw [W746.getD_eq h1, W746.getD_eq h2] at he
    exact (List.Nodup.getElem_inj_iff hnd).mp he
  · intro v hv
    rw [List.mem_toFinset] at hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨j, Finset.mem_range.mpr hj, W746.getD_eq hj⟩
  · intro j _; rfl

theorem W746.ext_card_eq_F : ∀ (r : ℕ) (w : List ℕ), w ≠ [] → W746.Good w →
    (W746.ext w r).card = W746.F r (W746.cut w) (W746.caps w) := by
  intro r
  induction r with
  | zero =>
    intro w _ hg
    rw [W746.ext_zero w hg]
    rfl
  | succ r ih =>
    intro w hw hg
    rw [W746.ext_succ_card hw hg, W746.sum_toFinset_eq_sum_range _ (W746.avail_nodup w)]
    show _ = ∑ j ∈ Finset.range (W746.caps w).length, W746.F r j (W746.upd (W746.cut w) (W746.caps w) j)
    have hlen : (W746.caps w).length = (W746.avail w).length := by simp [W746.caps]
    rw [hlen]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have hgv : W746.Good (w ++ [(W746.avail w).getD j 0]) :=
      (W746.good_append_iff hw hg _).mpr (by
        rw [W746.getD_eq hj]; exact List.getElem_mem hj)
    rw [ih _ (by simp) hgv, W746.cut_append hw hg hj, W746.caps_append hw hg hj]


def W746.toList {n : ℕ} (x : Fin n → Fin n) : List ℕ := List.ofFn (fun i => (x i).val)

theorem W746.toList_length {n : ℕ} (x : Fin n → Fin n) : (W746.toList x).length = n := by
  simp [W746.toList]

theorem W746.toList_getD {n : ℕ} (x : Fin n → Fin n) {i : ℕ} (hi : i < n) :
    (W746.toList x).getD i 0 = (x ⟨i, hi⟩).val := by
  rw [W746.getD_eq (by rw [W746.toList_length]; exact hi)]
  simp [W746.toList]

theorem W746.asc_take : ∀ (l : List ℕ) (i : ℕ), i ≤ l.length →
    W746.asc (l.take i) = ((Finset.range i).filter (fun j =>
      j + 1 < i ∧ l.getD j 0 ≤ l.getD (j + 1) 0)).card
  | [], i, hi => by
    simp only [List.length_nil, Nat.le_zero] at hi
    subst hi
    simp [W746.asc]
  | a :: t, 0, _ => by simp [W746.asc]
  | a :: t, 1, _ => by simp [W746.asc]
  | a :: t, k + 2, hi => by
    simp only [List.length_cons] at hi
    have ih := W746.asc_take t (k + 1) (by omega)
    rw [List.take_succ_cons]
    have htk : t.take (k + 1) ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [List.length_take] at this
      simp only [List.length_nil] at this
      omega
    have hcons : W746.asc (a :: t.take (k + 1)) =
        (if a ≤ (t.take (k + 1)).headD 0 then 1 else 0) + W746.asc (t.take (k + 1)) := by
      cases h : t.take (k + 1) with
      | nil => exact absurd h htk
      | cons b s => rfl
    have hhead : (t.take (k + 1)).headD 0 = t.getD 0 0 := by
      cases t with
      | nil => simp at htk
      | cons b s => simp
    rw [hcons, hhead, ih]
    have hcount : ((Finset.range (k + 2)).filter (fun j =>
        j + 1 < k + 2 ∧ (a :: t).getD j 0 ≤ (a :: t).getD (j + 1) 0)).card =
        (if a ≤ t.getD 0 0 then 1 else 0) +
        ((Finset.range (k + 1)).filter (fun j =>
          j + 1 < k + 1 ∧ t.getD j 0 ≤ t.getD (j + 1) 0)).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
      have hs : ∀ j ∈ Finset.range (k + 1),
          (if j + 1 + 1 < k + 2 ∧ (a :: t).getD (j + 1) 0 ≤ (a :: t).getD (j + 1 + 1) 0 then 1 else 0) =
          (if j + 1 < k + 1 ∧ t.getD j 0 ≤ t.getD (j + 1) 0 then 1 else 0) := by
        intro j _
        simp only [List.getD_cons_succ]
        by_cases h1 : j + 1 < k + 1
        · have h2 : j + 1 + 1 < k + 2 := by omega
          simp [h1, h2]
        · have h2 : ¬ j + 1 + 1 < k + 2 := by omega
          simp [h1, h2]
      rw [Finset.sum_congr rfl hs]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      by_cases h : a ≤ t.getD 0 0 <;> simp [h] <;> omega
    rw [hcount]

theorem W746.fin_le_iff {n : ℕ} (a b : Fin n) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

theorem W746.target_filter_card {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter (fun j =>
        ∃ k : Fin n, k.val = j.val + 1 ∧ k < i ∧ x j ≤ x k)).card =
      W746.asc ((W746.toList x).take i.val) := by
  rw [W746.asc_take _ _ (by rw [W746.toList_length]; exact i.isLt.le)]
  symm
  apply Finset.card_bij (fun j hj => (⟨j, by
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have := i.isLt
    omega⟩ : Fin n))
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hji, hlt, hle⟩ := hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hk : j + 1 < n := by have := i.isLt; omega
    have hjn : j < n := by omega
    refine ⟨⟨j + 1, hk⟩, rfl, ?_, ?_⟩
    · exact hlt
    · rw [W746.toList_getD x hjn, W746.toList_getD x hk] at hle
      exact hle
  · intro j1 h1 j2 h2 he
    exact congrArg Fin.val he
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨k, hk, hki, hxk⟩ := hj
    refine ⟨j.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      have hkn : k.val < n := k.isLt
      have hki' : k.val < i.val := hki
      refine ⟨by omega, by omega, ?_⟩
      rw [W746.toList_getD x j.isLt, W746.toList_getD x (by omega)]
      have hkeq : (⟨j.val + 1, by omega⟩ : Fin n) = k := Fin.ext hk.symm
      rw [hkeq]
      exact hxk
    · exact Fin.ext rfl

theorem W746.count_iff_fin {n : ℕ} (x : Fin n → Fin n) :
    (∀ v, (W746.toList x).count v ≤ 2) ↔
      (¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ x i = x j ∧ x j = x k) := by
  rw [W746.count_le_two_iff]
  constructor
  · intro h ⟨i, j, k, hij, hjk, e1, e2⟩
    apply h
    refine ⟨i.val, j.val, k.val, hij, hjk, by rw [W746.toList_length]; exact k.isLt, ?_, ?_⟩
    · rw [W746.toList_getD x i.isLt, W746.toList_getD x j.isLt]
      exact congrArg Fin.val e1
    · rw [W746.toList_getD x j.isLt, W746.toList_getD x k.isLt]
      exact congrArg Fin.val e2
  · intro h ⟨i, j, k, hij, hjk, hk, e1, e2⟩
    apply h
    have hn : k < n := by rw [← W746.toList_length (x := x)]; exact hk
    refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, hn⟩, hij, hjk, ?_, ?_⟩
    · apply Fin.ext
      rw [← W746.toList_getD x (by omega), ← W746.toList_getD x (by omega)]
      exact e1
    · apply Fin.ext
      rw [← W746.toList_getD x (by omega), ← W746.toList_getD x hn]
      exact e2

theorem W746.good_toList_iff {n : ℕ} (x : Fin n → Fin n) :
    W746.Good (W746.toList x) ↔
      ((∀ i : Fin n, i.val = 0 → (x i).val = 0) ∧
      ∀ i : Fin n, 0 < i.val →
        (x i).val ≤ 1 + ((Finset.univ : Finset (Fin n)).filter (fun j =>
          ∃ k : Fin n, k.val = j.val + 1 ∧ k < i ∧ x j ≤ x k)).card) ∧
      (¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ x i = x j ∧ x j = x k) := by
  unfold W746.Good
  constructor
  · rintro ⟨h0, hstep, hcnt⟩
    refine ⟨⟨?_, ?_⟩, (W746.count_iff_fin x).mp hcnt⟩
    · intro i hi
      by_cases hn : n = 0
      · subst hn; exact absurd i.isLt (by simp)
      · have hlen : 0 < (W746.toList x).length := by rw [W746.toList_length]; omega
        have hh := W746.headD_eq hlen
        rw [hh] at h0
        have hg := W746.getD_eq (l := W746.toList x) (i := 0) hlen
        rw [← hg, W746.toList_getD x (i := 0) (by omega)] at h0
        have hie : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hie]
        exact h0
    · intro i hi
      have := hstep i.val hi (by rw [W746.toList_length]; exact i.isLt)
      rw [W746.toList_getD x i.isLt, ← W746.target_filter_card] at this
      exact this
  · rintro ⟨⟨h0, hstep⟩, hav⟩
    refine ⟨?_, ?_, (W746.count_iff_fin x).mpr hav⟩
    · by_cases hn : n = 0
      · subst hn
        have : W746.toList x = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp [W746.toList]
        rw [this]; rfl
      · have hlen : 0 < (W746.toList x).length := by rw [W746.toList_length]; omega
        rw [W746.headD_eq hlen, ← W746.getD_eq hlen, W746.toList_getD x (i := 0) (by omega)]
        exact h0 ⟨0, by omega⟩ rfl
    · intro i hi0 hi
      rw [W746.toList_length] at hi
      have := hstep ⟨i, hi⟩ hi0
      rw [W746.target_filter_card] at this
      rw [W746.toList_getD x hi]
      exact this

theorem W746.card_target_eq_good (n : ℕ) :
    ((Finset.univ : Finset (Fin n → Fin n)).filter
      (fun x => ((∀ i : Fin n, i.val = 0 → (x i).val = 0) ∧
      ∀ i : Fin n, 0 < i.val →
        (x i).val ≤ 1 + ((Finset.univ : Finset (Fin n)).filter (fun j =>
          ∃ k : Fin n, k.val = j.val + 1 ∧ k < i ∧ x j ≤ x k)).card) ∧
      (¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ x i = x j ∧ x j = x k))).card =
    ((W746.words n).filter W746.Good).card := by
  symm
  apply Finset.card_bij (fun u hu => W746.toFun (n := n) u)
  · intro u hu
    simp only [Finset.mem_filter] at hu
    obtain ⟨huw, hg⟩ := hu
    have hl := W746.words_length huw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← W746.good_toList_iff]
    have : W746.toList (W746.toFun (n := n) u) = u := W746.ofFn_toFun hg hl
    rw [this]
    exact hg
  · intro u1 h1 u2 h2 he
    simp only [Finset.mem_filter] at h1 h2
    have e1 := W746.ofFn_toFun h1.2 (W746.words_length h1.1)
    have e2 := W746.ofFn_toFun h2.2 (W746.words_length h2.1)
    rw [← e1, ← e2]
    exact congrArg W746.toList he
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hg : W746.Good (W746.toList x) := (W746.good_toList_iff x).mpr hx
    refine ⟨W746.toList x, ?_, ?_⟩
    · simp only [Finset.mem_filter]
      exact ⟨W746.mem_words_of_good (W746.toList_length x) hg, hg⟩
    · funext i
      apply Fin.ext
      show (W746.toList x).getD i.val 0 % n = (x i).val
      rw [W746.toList_getD x i.isLt, Nat.mod_eq_of_lt (x i).isLt]

theorem W746.good_words_succ (m : ℕ) :
    ((W746.words (m + 1)).filter W746.Good).card = (W746.ext [0] m).card := by
  congr 1
  ext u
  simp only [Finset.mem_filter, W746.mem_ext, List.length_singleton]
  constructor
  · rintro ⟨hu, hg⟩
    have hl := W746.words_length hu
    refine ⟨by omega, hg, ?_⟩
    have hpos : 0 < u.length := by omega
    have h0 := hg.1
    rw [W746.headD_eq hpos] at h0
    refine ⟨u.tail, ?_⟩
    cases u with
    | nil => simp at hpos
    | cons a t =>
      subst h0; rfl
  · rintro ⟨hl, hg, hp⟩
    exact ⟨W746.mem_words_of_good (by omega) hg, hg⟩

theorem W746.good_words_zero : ((W746.words 0).filter W746.Good).card = 1 := by
  have : (W746.words 0).filter W746.Good = {[]} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, _⟩
      have := W746.words_length hu
      exact List.eq_nil_of_length_eq_zero this
    · intro hu
      subst hu
      refine ⟨?_, ?_⟩
      · unfold W746.words
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun i => i.elim0, by simp⟩
      · exact ⟨rfl, by intro i hi0 hi; simp at hi, by intro v; simp⟩
  rw [this]
  simp

def W746.count : ℕ → ℕ → List ℕ → ℕ :=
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

theorem W746.count_eq_F : ∀ (r cut : ℕ) (caps : List ℕ), W746.count r cut caps = W746.F r cut caps
  | 0, _, _ => rfl
  | r + 1, cut, caps => by
    show (Finset.range caps.length).sum (fun j =>
        W746.count r j (caps.take j ++ (if caps.getD j 0 = 2 then [1] else []) ++
          caps.drop (j + 1) ++ (if cut ≤ j then [2] else []))) =
      ∑ j ∈ Finset.range caps.length, W746.F r j (W746.upd cut caps j)
    apply Finset.sum_congr rfl
    intro j _
    rw [W746.count_eq_F r]
    rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro n
  rw [W746.card_target_eq_good]
  cases n with
  | zero =>
    rw [W746.good_words_zero]
  | succ m =>
    rw [W746.good_words_succ, W746.ext_card_eq_F m [0] (by simp) W746.good_singleton_zero,
      W746.cut_zero, W746.caps_zero, ← W746.count_eq_F]
    rfl

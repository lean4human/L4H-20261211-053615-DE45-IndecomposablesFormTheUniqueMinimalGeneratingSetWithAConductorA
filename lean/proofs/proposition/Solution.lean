import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro T _ c m hc hm
  have hmIndecomp : m ∈ indecomp T := by
    refine ⟨hm.1.1, hm.1.2, ?_⟩
    rintro ⟨a, b, ha, _, haPos, hbPos, hab⟩
    have hma : m ≤ a := hm.2 ⟨ha, haPos⟩
    omega
  have hbound (h : ℕ) (hh : h ∈ indecomp T) : h ≤ max m (c + m - 1) := by
    by_contra! hgt
    have hhm : m < h := lt_of_le_of_lt (le_max_left _ _) hgt
    have hch : c ≤ h - m := by
      have h := lt_of_le_of_lt (le_max_right m (c + m - 1)) hgt
      omega
    exact hh.2.2 ⟨m, h - m, hm.1.1, hc.1 _ hch, hm.1.2, by omega, by omega⟩
  have hclosure : AddSubmonoid.closure (indecomp T) = T := by
    refine le_antisymm (AddSubmonoid.closure_le.2 fun _ hx => hx.1) ?_
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_cases hzero : x = 0
      · subst x
        exact AddSubmonoid.zero_mem _
      by_cases hsplit : ∃ a b, a ∈ T ∧ b ∈ T ∧ 0 < a ∧ 0 < b ∧ a + b = x
      · obtain ⟨a, b, ha, hb, haPos, hbPos, rfl⟩ := hsplit
        exact AddSubmonoid.add_mem _ (ih a (by omega) ha) (ih b (by omega) hb)
      · exact AddSubmonoid.subset_closure ⟨hx, Nat.pos_of_ne_zero hzero, hsplit⟩
  refine ⟨hclosure, ?_, (Set.finite_Iic _).subset hbound, ⟨m, hmIndecomp⟩, ?_, hbound⟩
  · intro G _ hG x hx
    have hxG : x ∈ AddSubmonoid.closure G := hG ▸ hx.1
    refine AddSubmonoid.closure_induction (motive := fun a _ => a ∈ indecomp T → a ∈ G)
      (fun _ ha _ => ha) (fun ha => False.elim (Nat.lt_irrefl 0 ha.2.1)) ?_ hxG hx
    intro a b ha hb iha ihb hab
    by_cases ha0 : a = 0
    · subst a
      simpa using ihb (by simpa using hab)
    by_cases hb0 : b = 0
    · subst b
      simpa using iha (by simpa using hab)
    have haT : a ∈ T := hG ▸ ha
    have hbT : b ∈ T := hG ▸ hb
    exact False.elim (hab.2.2 ⟨a, b, haT, hbT, Nat.pos_of_ne_zero ha0, Nat.pos_of_ne_zero hb0, rfl⟩)
  · intro d hd
    have hall (a : ℕ) (ha : a ∈ T) : d ∣ a := by
      have ha' : a ∈ AddSubmonoid.closure (indecomp T) := by rwa [hclosure]
      exact AddSubmonoid.closure_induction (motive := fun x _ => d ∣ x) hd
        (dvd_zero d) (fun _ _ _ _ ha hb => dvd_add ha hb) ha'
    have h₁ := hall (c + 1) (hc.1 (c + 1) (by omega))
    have h₂ := hall (c + 2) (hc.1 (c + 2) (by omega))
    exact Nat.dvd_one.mp (by simpa [show c + 2 - (c + 1) = 1 by omega] using Nat.dvd_sub h₂ h₁)

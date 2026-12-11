import Target

private def singletonSupport (i : Fin 3) : ZDSupp :=
  ⟨{i}, by simp, by
    intro h
    have := congrArg Finset.card h
    simp at this⟩

private theorem supportSize (S : ZDSupp) : S.val.card = 1 ∨ S.val.card = 2 := by
  have pos := Finset.card_pos.mpr S.property.1
  have lt : S.val.card < 3 := by
    have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr S.property.2)
    simpa using h
  omega

private theorem pairsIntersect (S T : ZDSupp) (hS : S.val.card = 2) (hT : T.val.card = 2) :
    ¬ Disjoint S.val T.val := by
  intro hd
  have hs := Finset.card_union_of_disjoint hd
  have hbound := Finset.card_le_univ (S.val ∪ T.val)
  simp [hS, hT] at hs
  simp at hbound
  omega

private theorem pairAway (i : Fin 3) :
    ∃ S : ZDSupp, S.val.card = 2 ∧ i ∉ S.val := by
  have hall : ∀ i : Fin 3, ∃ S : ZDSupp, S.val.card = 2 ∧ i ∉ S.val := by decide
  exact hall i

private def occupied {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (S : ZDSupp) : ZDV a b c :=
  ⟨S, ⟨0, Finset.prod_pos fun i _ => by
    fin_cases i <;> simp [ZDParam] <;> omega⟩⟩

private def inFamily {a b c : ℕ} (family : Option (Fin 3)) (v : ZDV a b c) : Prop :=
  match family with
  | none => v.1.val.card = 2
  | some i => i ∈ v.1.val

private instance {a b c : ℕ} (family : Option (Fin 3)) (v : ZDV a b c) :
    Decidable (inFamily family v) :=
  match family with
  | none => inferInstanceAs (Decidable (v.1.val.card = 2))
  | some i => inferInstanceAs (Decidable (i ∈ v.1.val))

private theorem familyIndep {a b c : ℕ} (family : Option (Fin 3)) :
    (ZDH a b c).IsIndepSet {v | inFamily family v} := by
  intro u hu v hv _
  change ¬ Disjoint u.1.val v.1.val
  cases family with
  | none => exact pairsIntersect u.1 v.1 hu hv
  | some i =>
    intro hd
    exact Finset.disjoint_left.mp hd hu hv

private theorem familyMax {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (family : Option (Fin 3)) : IsMaxIndep (ZDH a b c) {v | inFamily family v} := by
  refine ⟨familyIndep family, ?_⟩
  intro u hu hsub
  apply Set.Subset.antisymm _ hsub
  intro v hv
  by_contra hn
  have separated : ∃ w : ZDV a b c, inFamily family w ∧ Disjoint v.1.val w.1.val := by
    cases family with
    | none =>
      change v.1.val.card ≠ 2 at hn
      have vc := (supportSize v.1).resolve_right hn
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp vc
      obtain ⟨S, hS, hAway⟩ := pairAway i
      refine ⟨occupied ha hab hbc S, hS, ?_⟩
      change Disjoint v.1.val S.val
      rwa [hi, Finset.disjoint_singleton_left]
    | some i =>
      change i ∉ v.1.val at hn
      refine ⟨occupied ha hab hbc (singletonSupport i), by simp [inFamily, occupied,
        singletonSupport], ?_⟩
      change Disjoint v.1.val {i}
      simpa using hn
  obtain ⟨w, hw, hd⟩ := separated
  have hne : v ≠ w := fun he => hn (he ▸ hw)
  exact hu hv (hsub hw) hne hd

private theorem classify {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (t : Set (ZDV a b c)) :
    IsMaxIndep (ZDH a b c) t ↔ ∃ family : Option (Fin 3), t = {v | inFamily family v} := by
  classical
  constructor
  · rintro ⟨hi, hm⟩
    by_cases hone : ∃ v ∈ t, v.1.val.card = 1
    · obtain ⟨v, hv, hc⟩ := hone
      obtain ⟨i, hS⟩ := Finset.card_eq_one.mp hc
      refine ⟨some i, (hm _ (familyIndep (some i)) ?_).symm⟩
      intro w hw
      change i ∈ w.1.val
      by_cases he : v = w
      · simp [← he, hS]
      · by_contra hni
        apply hi hv hw he
        change Disjoint v.1.val w.1.val
        rwa [hS, Finset.disjoint_singleton_left]
    · refine ⟨none, (hm _ (familyIndep none) ?_).symm⟩
      intro w hw
      exact (supportSize w.1).resolve_left (fun hc => hone ⟨w, hw, hc⟩)
  · rintro ⟨family, rfl⟩
    exact familyMax ha hab hbc family

private theorem classificationFrozen {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (t : Set (ZDV a b c)) :
    IsMaxIndep (ZDH a b c) t ↔
      (t = {x | x.1.val.card = 2} ∨ ∃ i : Fin 3, t = {x | i ∈ x.1.val}) := by
  rw [classify ha hab hbc t]
  exact ⟨fun ⟨family, h⟩ => match family with
    | none => Or.inl h
    | some i => Or.inr ⟨i, h⟩, fun h => h.elim (fun h₀ => ⟨none, h₀⟩)
      (fun ⟨i, hi⟩ => ⟨some i, hi⟩)⟩


private def familyFinset (a b c : ℕ) (family : Option (Fin 3)) : Finset (ZDV a b c) :=
  Finset.univ.filter (inFamily family)

private theorem coeFamilyFinset {a b c : ℕ} (family : Option (Fin 3)) :
    (familyFinset a b c family : Set (ZDV a b c)) = {v | inFamily family v} := by
  ext v
  simp [familyFinset]

private theorem familyInj {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    Function.Injective (familyFinset a b c) := by
  intro f g hfg
  have hv (v : ZDV a b c) : inFamily f v ↔ inFamily g v := by
    have he := congrArg (fun s : Finset (ZDV a b c) => v ∈ s) hfg
    simpa [familyFinset] using he.to_iff
  cases f with
  | none =>
    cases g with
    | none => rfl
    | some j =>
      have h := (hv (occupied ha hab hbc (singletonSupport j))).mpr (by
        simp [inFamily, occupied, singletonSupport])
      simp [inFamily, occupied, singletonSupport] at h
  | some i =>
    have h := (hv (occupied ha hab hbc (singletonSupport i))).mp (by
      simp [inFamily, occupied, singletonSupport])
    cases g with
    | none => simp [inFamily, occupied, singletonSupport] at h
    | some j =>
      have : j = i := by simpa [inFamily, occupied, singletonSupport] using h
      exact congrArg some this.symm

private def familyExponent (a b c : ℕ) : Option (Fin 3) → ℕ
  | none => a * b + a * c + b * c
  | some i => (![a + (a * b + a * c), b + (a * b + b * c), c + (a * c + b * c)] :
      Fin 3 → ℕ) i

private def support01 : ZDSupp := ⟨{0, 1}, by decide⟩
private def support02 : ZDSupp := ⟨{0, 2}, by decide⟩
private def support12 : ZDSupp := ⟨{1, 2}, by decide⟩

private def supportFamily : Option (Fin 3) → Finset ZDSupp
  | none => {support01, support02, support12}
  | some i => (![{singletonSupport 0, support01, support02},
                  {singletonSupport 1, support01, support12},
                  {singletonSupport 2, support02, support12}] : Fin 3 → Finset ZDSupp) i

private theorem supportFamilySpec : ∀ (f : Option (Fin 3)) (S : ZDSupp),
    S ∈ supportFamily f ↔ (match f with | none => S.val.card = 2 | some i => i ∈ S.val) := by
  intro f
  cases f with
  | none =>
    have h : ∀ S : ZDSupp, S ∈ supportFamily none ↔ S.val.card = 2 := by decide
    exact h
  | some i =>
    have h : ∀ (i : Fin 3) (S : ZDSupp),
        S ∈ supportFamily (some i) ↔ i ∈ S.val := by decide
    exact h i

private theorem familyCard (a b c : ℕ) (f : Option (Fin 3)) :
    (familyFinset a b c f).card = familyExponent a b c f := by
  have eq : familyFinset a b c f =
      (supportFamily f).sigma (fun (S : ZDSupp) => Finset.univ :
        (S : ZDSupp) → Finset (Fin (∏ i ∈ S.val, ZDParam a b c i))) := by
    ext ⟨S, j⟩
    simp only [familyFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma,
      and_true, supportFamilySpec]
    cases f <;> rfl
  rw [eq, Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_fin]
  have sumPair (i j : Fin 3) (hne : i ≠ j) :
      (∏ k ∈ ({i, j} : Finset (Fin 3)), ZDParam a b c k) =
        ZDParam a b c i * ZDParam a b c j := by simp [Finset.prod_insert, hne]
  have hn01 : support01 ≠ support12 := by decide
  have hn02 : support02 ≠ support12 := by decide
  have hn03 : support01 ≠ support02 := by decide
  have hSingle0ab : singletonSupport 0 ∉ ({support01, support02} : Finset ZDSupp) := by decide
  have hSingle1ab : singletonSupport 1 ∉ ({support01, support12} : Finset ZDSupp) := by decide
  have hSingle2ab : singletonSupport 2 ∉ ({support02, support12} : Finset ZDSupp) := by decide
  cases f with
  | none =>
    rw [supportFamily, Finset.sum_insert (by simp [hn01, hn03]),
      Finset.sum_insert (by simp [hn02]), Finset.sum_singleton]
    change (∏ i ∈ ({0, 1} : Finset (Fin 3)), ZDParam a b c i) +
      ((∏ i ∈ ({0, 2} : Finset (Fin 3)), ZDParam a b c i) +
       (∏ i ∈ ({1, 2} : Finset (Fin 3)), ZDParam a b c i)) = _
    rw [sumPair 0 1 (by decide), sumPair 0 2 (by decide), sumPair 1 2 (by decide)]
    simp [familyExponent, ZDParam, Nat.add_assoc]
  | some i =>
    fin_cases i
    · change ∑ S ∈ ({singletonSupport 0, support01, support02} : Finset ZDSupp),
          (∏ j ∈ S.val, ZDParam a b c j) = _
      rw [Finset.sum_insert hSingle0ab, Finset.sum_insert (by simp [hn03]),
        Finset.sum_singleton]
      change (∏ j ∈ ({0} : Finset (Fin 3)), ZDParam a b c j) +
        ((∏ j ∈ ({0, 1} : Finset (Fin 3)), ZDParam a b c j) +
         (∏ j ∈ ({0, 2} : Finset (Fin 3)), ZDParam a b c j)) = _
      rw [sumPair 0 1 (by decide), sumPair 0 2 (by decide)]
      simp [familyExponent, ZDParam]
    · change ∑ S ∈ ({singletonSupport 1, support01, support12} : Finset ZDSupp),
          (∏ j ∈ S.val, ZDParam a b c j) = _
      rw [Finset.sum_insert hSingle1ab, Finset.sum_insert (by simp [hn01]),
        Finset.sum_singleton]
      change (∏ j ∈ ({1} : Finset (Fin 3)), ZDParam a b c j) +
        ((∏ j ∈ ({0, 1} : Finset (Fin 3)), ZDParam a b c j) +
         (∏ j ∈ ({1, 2} : Finset (Fin 3)), ZDParam a b c j)) = _
      rw [sumPair 0 1 (by decide), sumPair 1 2 (by decide)]
      simp [familyExponent, ZDParam]
    · change ∑ S ∈ ({singletonSupport 2, support02, support12} : Finset ZDSupp),
          (∏ j ∈ S.val, ZDParam a b c j) = _
      rw [Finset.sum_insert hSingle2ab, Finset.sum_insert (by simp [hn02]),
        Finset.sum_singleton]
      change (∏ j ∈ ({2} : Finset (Fin 3)), ZDParam a b c j) +
        ((∏ j ∈ ({0, 2} : Finset (Fin 3)), ZDParam a b c j) +
         (∏ j ∈ ({1, 2} : Finset (Fin 3)), ZDParam a b c j)) = _
      rw [sumPair 0 2 (by decide), sumPair 1 2 (by decide)]
      simp [familyExponent, ZDParam]

private theorem countFrozen {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (k : ℕ) :
    maxIndepCount (ZDH a b c) k =
      (if k = a * b + a * c + b * c then 1 else 0) +
      (if k = a + (a * b + a * c) then 1 else 0) +
      (if k = b + (a * b + b * c) then 1 else 0) +
      (if k = c + (a * c + b * c) then 1 else 0) := by
  classical
  let map : {f : Option (Fin 3) // k = familyExponent a b c f} →
      {t : Finset (ZDV a b c) // t.card = k ∧ IsMaxIndep (ZDH a b c) (t : Set (ZDV a b c))} :=
    fun f => ⟨familyFinset a b c f.val, (familyCard a b c f.val).trans f.property.symm,
      coeFamilyFinset f.val ▸ familyMax ha hab hbc f.val⟩
  have hBij : Function.Bijective map := by
    constructor
    · intro f g he
      apply Subtype.ext
      exact familyInj ha hab hbc (congrArg Subtype.val he)
    · intro ⟨t, hcard, hmax⟩
      obtain ⟨f, he⟩ := (classify ha hab hbc _).mp hmax
      have htf : familyFinset a b c f = t := by
        ext v
        change v ∈ (familyFinset a b c f : Set (ZDV a b c)) ↔ v ∈ (t : Set (ZDV a b c))
        rw [coeFamilyFinset, he]
      exact ⟨⟨f, by rw [← familyCard, htf, hcard]⟩, Subtype.ext htf⟩
  rw [maxIndepCount, ← Nat.card_congr (Equiv.ofBijective map hBij),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum :
      (∑ f : Option (Fin 3), if k = familyExponent a b c f then 1 else 0 : ℕ) =
        (Finset.univ.filter (fun f => k = familyExponent a b c f)).card :=
    Finset.sum_boole _ _
  rw [← hsum]
  rw [Fintype.sum_option, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [familyExponent, Nat.add_assoc]
  rfl

private def coefficient (A U V W k : ℕ) : ℕ :=
  (if k = A then 1 else 0) + (if k = U then 1 else 0) +
    (if k = V then 1 else 0) + (if k = W then 1 else 0)

private def supported (A U V W k : ℕ) : Prop := k = A ∨ k = U ∨ k = V ∨ k = W

private theorem coefficient_pos (A U V W k : ℕ) :
    0 < coefficient A U V W k ↔ supported A U V W k := by
  unfold coefficient supported
  split_ifs <;> simp_all

private theorem shape {a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b + 2 ≤ c)
    (hb : Even b) (hc : Even c) :
    let A := a * b + a * c + b * c
    let U := a + (a * b + a * c)
    let V := b + (a * b + b * c)
    let W := c + (a * c + b * c)
    let d := coefficient A U V W
    (¬ ∃ m, (∀ j, j < m → d j ≤ d (j + 1)) ∧
      (∀ j, m ≤ j → d (j + 1) ≤ d j)) ∧
    ((∀ k, 1 ≤ k → d (k - 1) * d (k + 1) ≤ d k ^ 2) ↔
      |(c : ℤ) - (a : ℤ) * (b : ℤ)| ≠ 2) := by
  let A := a * b + a * c + b * c
  let U := a + (a * b + a * c)
  let V := b + (a * b + b * c)
  let W := c + (a * c + b * c)
  let d := coefficient A U V W
  let s := supported A U V W
  change (¬ ∃ m, (∀ j, j < m → d j ≤ d (j + 1)) ∧
    (∀ j, m ≤ j → d (j + 1) ≤ d j)) ∧
    ((∀ k, 1 ≤ k → d (k - 1) * d (k + 1) ≤ d k ^ 2) ↔
      |(c : ℤ) - (a : ℤ) * (b : ℤ)| ≠ 2)
  have dpos (k) : 0 < d k ↔ s k := coefficient_pos A U V W k
  have dzeros (k) : d k = 0 ↔ ¬ s k := by
    rw [← dpos, Nat.not_lt, Nat.le_zero]
  have huv : U + 3 ≤ V := by
    have h₁ : (a + 1) * c ≤ b * c := Nat.mul_le_mul_right c (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h₁
    dsimp [U, V]
    omega
  have hvw : V + 4 ≤ W := by
    have h₁ : a * (b + 2) ≤ a * c := Nat.mul_le_mul_left a hbc
    rw [Nat.mul_add] at h₁
    dsimp [V, W]
    omega
  have hva : V + 2 ≤ A := by
    have h₁ : 1 * c ≤ a * c := Nat.mul_le_mul_right c ha
    dsimp [V, A]
    omega
  have hcloseVA (he : V + 2 = A) : A + 2 = W := by
    have ha1 : a = 1 := by
      by_contra hn
      have hm : 2 * c ≤ a * c := Nat.mul_le_mul_right c (by omega)
      dsimp [V, A] at he
      omega
    have eqmid : V + W = A + A := by
      dsimp [V, W, A]
      simp [ha1]
      omega
    omega
  obtain ⟨x, hx⟩ : Even A := ((hb.mul_left a).add (hc.mul_left a)).add (hc.mul_left b)
  obtain ⟨y, hy⟩ : Even W := hc.add ((hc.mul_left a).add (hc.mul_left b))
  have noNext (k : ℕ) (hk : s k) : ¬ s (k + 1) := by
    dsimp [s, supported] at hk ⊢
    rintro (h | h | h | h) <;> rcases hk with (hk | hk | hk | hk) <;> omega
  have twoApart (k : ℕ) (hk : s k) (hn : s (k + 2)) : A + 2 = W ∨ W + 2 = A := by
    dsimp [s, supported] at hk hn
    rcases hn with (h | h | h | h) <;>
      rcases hk with (hk | hk | hk | hk) <;> omega
  have hdiff : (W : ℤ) - (A : ℤ) = (c : ℤ) - (a : ℤ) * (b : ℤ) := by
    dsimp [W, A]
    ring
  have diffTwo : |(c : ℤ) - (a : ℤ) * (b : ℤ)| = 2 ↔ A + 2 = W ∨ W + 2 = A := by
    rw [← hdiff]
    rcases le_total A W with hon | hon
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega
  constructor
  · rintro ⟨m, hinc, hdec⟩
    have hU : 0 < d U := (dpos U).mpr (Or.inr (Or.inl rfl))
    have hV : 0 < d V := (dpos V).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hzU : d (U + 1) = 0 := (dzeros _).mpr (noNext U ((dpos U).mp hU))
    have hmU : m ≤ U := by
      by_contra hc
      have hh := hinc U (by omega)
      omega
    have hzV : d (V - 1) = 0 := by
      apply (dzeros _).mpr
      dsimp [s, supported]
      omega
    have hh := hdec (V - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ V), hzV, Nat.le_zero] at hh
    exact hV.ne' hh
  · constructor
    · intro hlog he
      obtain h | h := diffTwo.mp he
      · have h₁ : 0 < d A := (dpos A).mpr (Or.inl rfl)
        have h₂ : 0 < d (A + 2) := (dpos _).mpr (Or.inr (Or.inr (Or.inr h)))
        have hz : d (A + 1) = 0 := (dzeros _).mpr (noNext A ((dpos A).mp h₁))
        have hh := hlog (A + 1) (by omega)
        rw [Nat.add_sub_cancel, hz, Nat.zero_pow (by decide), Nat.le_zero] at hh
        exact (Nat.mul_pos h₁ h₂).ne' hh
      · have h₁ : 0 < d W := (dpos W).mpr (Or.inr (Or.inr (Or.inr rfl)))
        have h₂ : 0 < d (W + 2) := (dpos _).mpr (Or.inl h)
        have hz : d (W + 1) = 0 := (dzeros _).mpr (noNext W ((dpos W).mp h₁))
        have hh := hlog (W + 1) (by omega)
        rw [Nat.add_sub_cancel, hz, Nat.zero_pow (by decide), Nat.le_zero] at hh
        exact (Nat.mul_pos h₁ h₂).ne' hh
    · intro hdiffNe k hk
      by_cases hleft : s (k - 1)
      · have hright : ¬ s (k + 1) := by
          intro hh
          have yek : (k - 1) + 2 = k + 1 := by omega
          exact hdiffNe (diffTwo.mpr (twoApart (k - 1) hleft (yek ▸ hh)))
        rw [(dzeros _).mpr hright, Nat.mul_zero]
        exact Nat.zero_le _
      · rw [(dzeros _).mpr hleft, Nat.zero_mul]
        exact Nat.zero_le _

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro a b c ha hab hbc
    exact ⟨classificationFrozen ha hab hbc, countFrozen ha hab hbc⟩
  · intro p q r hp hq hr hpq hqr
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hr2 := hr.two_le
    have hqodd := hq.eq_two_or_odd.resolve_left (by omega)
    have hrodd := hr.eq_two_or_odd.resolve_left (by omega)
    have ha : 1 ≤ p - 1 := by omega
    have hab : p - 1 < q - 1 := by omega
    have hbc : q - 1 + 2 ≤ r - 1 := by omega
    have hb : Even (q - 1) := ⟨(q - 1) / 2, by omega⟩
    have hc : Even (r - 1) := ⟨(r - 1) / 2, by omega⟩
    have h (k : ℕ) : maxIndepCount (ZDH (p - 1) (q - 1) (r - 1)) k =
        coefficient _ _ _ _ k := countFrozen ha (by omega) (by omega) k
    have hs := shape ha hab hbc hb hc
    simp only [h]
    simpa only [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q),
      Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] using hs

import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1

-- Step Erdos723.erdos_723.variants.eq_12.R2.H1.R1.H2: hypothesis H2 of reduction Erdos723.erdos_723.variants.eq_12.R2.H1.R1
-- Credit: @liwenbo92

namespace Erdos723R2H1R1H2

open Classical

abbrev P := Fin 12 × Fin 12

def tr (f : Fin 10 → P → Fin 12) (L : Finset P) : Prop :=
  L.card = 12 ∧ ∀ i, Set.InjOn (f i) L

def adj (f : Fin 10 → P → Fin 12) (x y : P) : Prop :=
  x ≠ y ∧ ∀ i : Fin 10, f i x ≠ f i y

noncomputable def N (f : Fin 10 → P → Fin 12) (x : P) : Finset P :=
  Finset.univ.filter (adj f x)

noncomputable def line (f : Fin 10 → P → Fin 12) (i : Fin 10) (a : Fin 12) : Finset P :=
  Finset.univ.filter (fun x => f i x = a)

noncomputable def col (f : Fin 10 → P → Fin 12) (x : P) : Finset P :=
  Finset.univ.filter (fun y => y ≠ x ∧ ∃ i : Fin 10, f i y = f i x)

lemma adj_symm {f : Fin 10 → P → Fin 12} {x y : P} (h : adj f x y) : adj f y x :=
  ⟨h.1.symm, fun i => (h.2 i).symm⟩

lemma adj_irrefl {f : Fin 10 → P → Fin 12} (x : P) : ¬ adj f x x :=
  fun h => h.1 rfl

lemma mem_N_comm {f : Fin 10 → P → Fin 12} {x y : P} : y ∈ N f x ↔ x ∈ N f y := by
  simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨adj_symm, adj_symm⟩

lemma not_mem_N_self {f : Fin 10 → P → Fin 12} (x : P) : x ∉ N f x := by
  simp [N, adj]

lemma tr_iff_clique {f : Fin 10 → P → Fin 12} (L : Finset P) :
    tr f L ↔ L.card = 12 ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → adj f x y := by
  constructor
  · rintro ⟨hcard, hinj⟩
    refine ⟨hcard, fun x hx y hy hxy => ⟨hxy, fun i hfi => hxy (hinj i hx hy hfi)⟩⟩
  · rintro ⟨hcard, hadj⟩
    refine ⟨hcard, fun i x hx y hy hfi => ?_⟩
    by_contra hxy
    exact (hadj x hx y hy hxy).2 i hfi

lemma tr_image_eq_univ {f : Fin 10 → P → Fin 12} {L : Finset P} (hL : tr f L) (i : Fin 10) :
    L.image (f i) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn (hL.2 i), hL.1]
  simp

section Net
variable {f : Fin 10 → P → Fin 12}
variable (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))

include hf

lemma pair_bijective {i j : Fin 10} (hij : i ≠ j) :
    Function.Bijective (fun x : P => (f i x, f j x)) :=
  Finite.injective_iff_bijective.mp (hf i j hij)

lemma exists_unique_pair {i j : Fin 10} (hij : i ≠ j) (a b : Fin 12) :
    ∃! x : P, f i x = a ∧ f j x = b := by
  obtain ⟨x, hx⟩ := (pair_bijective hf hij).2 (a, b)
  refine ⟨x, ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩, ?_⟩
  intro y ⟨hy1, hy2⟩
  apply hf i j hij
  exact Prod.ext (hy1.trans (congrArg Prod.fst hx).symm) (hy2.trans (congrArg Prod.snd hx).symm)

lemma card_line (i : Fin 10) (a : Fin 12) : (line f i a).card = 12 := by
  let j : Fin 10 := if i = 0 then 1 else 0
  have hij : i ≠ j := by
    dsimp [j]
    split_ifs with h
    · subst h; decide
    · exact h
  have hinj : Set.InjOn (f j) (line f i a : Set P) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, line, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    apply hf i j hij
    exact Prod.ext (hx.trans hy.symm) hxy
  have himg : (line f i a).image (f j) = Finset.univ := by
    ext b
    simp only [Finset.mem_image, line, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := exists_unique_pair hf hij a b
    exact ⟨x, hx1, hx2⟩
  calc
    (line f i a).card = ((line f i a).image (f j)).card := (Finset.card_image_of_injOn hinj).symm
    _ = (Finset.univ : Finset (Fin 12)).card := by rw [himg]
    _ = 12 := by simp

lemma card_col (x : P) : (col f x).card = 110 := by
  have hEq : col f x = Finset.univ.biUnion (fun i : Fin 10 => (line f i (f i x)).erase x) := by
    ext y
    simp only [col, line, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase]
    constructor
    · rintro ⟨hyx, i, hi⟩
      exact ⟨i, hyx, hi⟩
    · rintro ⟨i, hyx, hi⟩
      exact ⟨hyx, i, hi⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 10))
      (fun i => (line f i (f i x)).erase x) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hyi hyj
    simp only [Finset.mem_erase, line, Finset.mem_filter, Finset.mem_univ, true_and] at hyi hyj
    have : y = x := hf i j hij (Prod.ext hyi.2 hyj.2)
    exact hyi.1 this
  rw [hEq, Finset.card_biUnion hdisj]
  have hterm : ∀ i : Fin 10, ((line f i (f i x)).erase x).card = 11 := by
    intro i
    have hxmem : x ∈ line f i (f i x) := by simp [line]
    rw [Finset.card_erase_of_mem hxmem, card_line hf i (f i x)]
  simp [hterm]

lemma card_N (x : P) : (N f x).card = 33 := by
  have hdisj : Disjoint (N f x) (col f x) := by
    rw [Finset.disjoint_left]
    intro y hyN hyC
    simp only [N, adj, col, Finset.mem_filter, Finset.mem_univ, true_and] at hyN hyC
    obtain ⟨_, i, hi⟩ := hyC
    exact hyN.2 i hi.symm
  have hunion : N f x ∪ col f x = Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_union, N, adj, col, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (⟨hxy, _⟩ | ⟨hyx, _⟩)
      · exact hxy.symm
      · exact hyx
    · intro hyx
      by_cases h : ∃ i : Fin 10, f i y = f i x
      · exact Or.inr ⟨hyx, h⟩
      · push Not at h
        exact Or.inl ⟨hyx.symm, fun i => (h i).symm⟩
  have hsum : (N f x).card + (col f x).card = (Finset.univ.erase x : Finset P).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have huniv : (Finset.univ.erase x : Finset P).card = 143 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x)]
    simp [P]
  rw [card_col hf x, huniv] at hsum
  omega

lemma card_col_inter (x y : P) (hxy : adj f x y) : (col f x ∩ col f y).card = 90 := by
  let offDiag : Finset (Fin 10 × Fin 10) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hoff : offDiag.card = 90 := by decide
  rw [← hoff]
  symm
  refine Finset.card_bij
    (fun p hp => Classical.choose (exists_unique_pair hf (Finset.mem_filter.mp hp).2 (f p.1 x) (f p.2 y)))
    ?_ ?_ ?_
  · intro p hp
    have hp' : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hspec := (Classical.choose_spec (exists_unique_pair hf hp' (f p.1 x) (f p.2 y))).1
    set z := Classical.choose (exists_unique_pair hf hp' (f p.1 x) (f p.2 y))
    have hzx : z ≠ x := by
      intro h; rw [h] at hspec; exact hxy.2 p.2 hspec.2
    have hzy : z ≠ y := by
      intro h; rw [h] at hspec; exact hxy.2 p.1 hspec.1.symm
    simp only [Finset.mem_inter, col, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨hzx, p.1, hspec.1⟩, ⟨hzy, p.2, hspec.2⟩⟩
  · intro p1 hp1 p2 hp2 heq
    have hp1' : p1.1 ≠ p1.2 := (Finset.mem_filter.mp hp1).2
    have hp2' : p2.1 ≠ p2.2 := (Finset.mem_filter.mp hp2).2
    have h1 := (Classical.choose_spec (exists_unique_pair hf hp1' (f p1.1 x) (f p1.2 y))).1
    have h2 := (Classical.choose_spec (exists_unique_pair hf hp2' (f p2.1 x) (f p2.2 y))).1
    set z := Classical.choose (exists_unique_pair hf hp1' (f p1.1 x) (f p1.2 y))
    rw [← heq] at h2
    have h1eq : p1.1 = p2.1 := by
      by_contra hne
      have hzx : z = x := hf p1.1 p2.1 hne (Prod.ext h1.1 h2.1)
      rw [hzx] at h1
      exact hxy.2 p1.2 h1.2
    have h2eq : p1.2 = p2.2 := by
      by_contra hne
      have hzy : z = y := hf p1.2 p2.2 hne (Prod.ext h1.2 h2.2)
      rw [hzy] at h1
      exact hxy.2 p1.1 h1.1.symm
    exact Prod.ext h1eq h2eq
  · intro z hz
    simp only [Finset.mem_inter, col, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨⟨hzx, i, hi⟩, ⟨hzy, j, hj⟩⟩ := hz
    have hij : i ≠ j := by
      intro h; subst h
      exact hxy.2 i (hi.symm.trans hj)
    have hp : (i, j) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    refine ⟨(i, j), hp, ?_⟩
    have huniq := (Classical.choose_spec (exists_unique_pair hf hij (f i x) (f j y))).2
    exact (huniq z ⟨hi, hj⟩).symm

lemma card_N_inter (x y : P) (hxy : adj f x y) : (N f x ∩ N f y).card = 12 := by
  have hdisj : Disjoint (N f x ∩ N f y) (col f x ∪ col f y) := by
    rw [Finset.disjoint_left]
    intro z hzN hzC
    simp only [Finset.mem_inter, N, adj, Finset.mem_filter, Finset.mem_univ, true_and] at hzN
    simp only [Finset.mem_union, col, Finset.mem_filter, Finset.mem_univ, true_and] at hzC
    rcases hzC with ⟨_, i, hi⟩ | ⟨_, j, hj⟩
    · exact hzN.1.2 i hi.symm
    · exact hzN.2.2 j hj.symm
  have hunion : (N f x ∩ N f y) ∪ (col f x ∪ col f y) = (Finset.univ.erase x).erase y := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, N, adj, col, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro (⟨⟨hxz, _⟩, ⟨hyz, _⟩⟩ | ⟨hzx, i, hi⟩ | ⟨hzy, j, hj⟩)
      · exact ⟨hyz.symm, hxz.symm⟩
      · refine ⟨?_, hzx⟩
        intro h; rw [h] at hi; exact hxy.2 i hi.symm
      · refine ⟨hzy, ?_⟩
        intro h; rw [h] at hj; exact hxy.2 j hj
    · rintro ⟨hzy, hzx⟩
      by_cases h1 : ∃ i : Fin 10, f i z = f i x
      · exact Or.inr (Or.inl ⟨hzx, h1⟩)
      · by_cases h2 : ∃ j : Fin 10, f j z = f j y
        · exact Or.inr (Or.inr ⟨hzy, h2⟩)
        · push Not at h1 h2
          exact Or.inl ⟨⟨hzx.symm, fun i => (h1 i).symm⟩, ⟨hzy.symm, fun j => (h2 j).symm⟩⟩
  have hcu : (col f x ∪ col f y).card = 130 := by
    have h := Finset.card_union_add_card_inter (col f x) (col f y)
    rw [card_col hf x, card_col hf y, card_col_inter hf x y hxy] at h
    omega
  have huniv : ((Finset.univ.erase x).erase y : Finset P).card = 142 := by
    have hy_mem : y ∈ (Finset.univ.erase x : Finset P) :=
      Finset.mem_erase.mpr ⟨hxy.1.symm, Finset.mem_univ y⟩
    rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x)]
    simp [P]
  have hsum : (N f x ∩ N f y).card + (col f x ∪ col f y).card =
      ((Finset.univ.erase x).erase y : Finset P).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hcu, huniv] at hsum
  omega

lemma card_N_inter_tr {L : Finset P} (hL : tr f L) {x : P} (hx : x ∉ L) :
    (N f x ∩ L).card = 2 := by
  let hit : Finset P := L.filter (fun y => ∃ i : Fin 10, f i y = f i x)
  have hhit_card : hit.card = 10 := by
    have h10 : (Finset.univ : Finset (Fin 10)).card = 10 := by simp
    rw [← h10]
    symm
    have hex : ∀ i : Fin 10, ∃ y ∈ L, f i y = f i x := by
      intro i
      have : f i x ∈ L.image (f i) := by rw [tr_image_eq_univ hL i]; exact Finset.mem_univ _
      exact Finset.mem_image.mp this
    refine Finset.card_bij (fun i _ => Classical.choose (hex i)) ?_ ?_ ?_
    · intro i _
      have hs := Classical.choose_spec (hex i)
      exact Finset.mem_filter.mpr ⟨hs.1, i, hs.2⟩
    · intro i _ j _ heq
      have hsi := Classical.choose_spec (hex i)
      have hsj := Classical.choose_spec (hex j)
      rw [← heq] at hsj
      by_contra hij
      have hEq : Classical.choose (hex i) = x := hf i j hij (Prod.ext hsi.2 hsj.2)
      rw [hEq] at hsi
      exact hx hsi.1
    · intro y hy
      simp only [hit, Finset.mem_filter] at hy
      obtain ⟨hyL, i, hi⟩ := hy
      refine ⟨i, Finset.mem_univ i, ?_⟩
      have hsi := Classical.choose_spec (hex i)
      exact hL.2 i hsi.1 hyL (hsi.2.trans hi.symm)
  have hdisj : Disjoint (N f x ∩ L) hit := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_inter, N, adj, Finset.mem_filter, Finset.mem_univ, true_and] at hy1
    simp only [hit, Finset.mem_filter] at hy2
    obtain ⟨_, i, hi⟩ := hy2
    exact hy1.1.2 i hi.symm
  have hunion : (N f x ∩ L) ∪ hit = L := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, N, adj, hit, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hyL⟩ | ⟨hyL, _⟩) <;> exact hyL
    · intro hyL
      have hxy : x ≠ y := fun h => hx (h ▸ hyL)
      by_cases h : ∃ i : Fin 10, f i y = f i x
      · exact Or.inr ⟨hyL, h⟩
      · push Not at h
        exact Or.inl ⟨⟨hxy, fun i => (h i).symm⟩, hyL⟩
  have hsum : (N f x ∩ L).card + hit.card = L.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hhit_card, hL.1] at hsum
  omega

lemma card_inter_tr_le_one {L M : Finset P} (hL : tr f L) (hM : tr f M) (hne : L ≠ M) :
    (L ∩ M).card ≤ 1 := by
  have hML : (M \ L).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (Finset.eq_of_subset_of_card_le h (by rw [hL.1, hM.1])).symm
  obtain ⟨x, hx⟩ := hML
  rw [Finset.mem_sdiff] at hx
  have hsub : L ∩ M ⊆ N f x ∩ L := by
    intro y hy
    rw [Finset.mem_inter] at hy ⊢
    refine ⟨?_, hy.1⟩
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    have hxy : x ≠ y := fun h => hx.2 (h ▸ hy.1)
    exact ((tr_iff_clique M).mp hM).2 x hx.1 y hy.2 hxy
  have hle2 : (L ∩ M).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (card_N_inter_tr hf hL hx.2).le
  by_contra hgt1
  have heq2 : (L ∩ M).card = 2 := by omega
  obtain ⟨u, v, huv, hLM⟩ := Finset.card_eq_two.mp heq2
  have huL : u ∈ L := (Finset.mem_inter.mp (hLM ▸ Finset.mem_insert_self u {v})).1
  have hvL : v ∈ L := (Finset.mem_inter.mp (hLM ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
  have huM : u ∈ M := (Finset.mem_inter.mp (hLM ▸ Finset.mem_insert_self u {v})).2
  have hvM : v ∈ M := (Finset.mem_inter.mp (hLM ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
  have hadj : adj f u v := ((tr_iff_clique L).mp hL).2 u huL v hvL huv
  let L' := (L.erase u).erase v
  let M' := (M.erase u).erase v
  have hL'_sub : L' ⊆ N f u ∩ N f v := by
    intro w hw
    simp only [L', Finset.mem_erase] at hw
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique L).mp hL).2 u huL w hw.2.2 hw.2.1.symm⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique L).mp hL).2 v hvL w hw.2.2 hw.1.symm⟩⟩
  have hM'_sub : M' ⊆ N f u ∩ N f v := by
    intro w hw
    simp only [M', Finset.mem_erase] at hw
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique M).mp hM).2 u huM w hw.2.2 hw.2.1.symm⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique M).mp hM).2 v hvM w hw.2.2 hw.1.symm⟩⟩
  have hdisj : Disjoint L' M' := by
    rw [Finset.disjoint_left]
    intro w hwL hwM
    simp only [L', M', Finset.mem_erase] at hwL hwM
    have hwLM : w ∈ L ∩ M := Finset.mem_inter.mpr ⟨hwL.2.2, hwM.2.2⟩
    rw [hLM] at hwLM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwLM
    rcases hwLM with rfl | rfl
    · exact hwL.2.1 rfl
    · exact hwL.1 rfl
  have hL'_card : L'.card = 10 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvL⟩),
        Finset.card_erase_of_mem huL, hL.1]
  have hM'_card : M'.card = 10 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvM⟩),
        Finset.card_erase_of_mem huM, hM.1]
  have hle12 : (L' ∪ M').card ≤ (N f u ∩ N f v).card :=
    Finset.card_le_card (Finset.union_subset hL'_sub hM'_sub)
  rw [Finset.card_union_of_disjoint hdisj, hL'_card, hM'_card, card_N_inter hf u v hadj] at hle12
  omega

lemma inter_tr_eq_singleton {L M : Finset P} (hL : tr f L) (hM : tr f M) (hne : L ≠ M)
    {x : P} (hxL : x ∈ L) (hxM : x ∈ M) : L ∩ M = {x} := by
  have hle := card_inter_tr_le_one hf hL hM hne
  have hsub : {x} ⊆ L ∩ M := Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hxL, hxM⟩)
  exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hle)).symm

lemma mate_tr {L M : Finset P} (hL : tr f L) (hM : tr f M) (hne : L ≠ M)
    {x : P} (hxL : x ∈ L) (hxM : x ∈ M) :
    let B := (N f x \ L) \ (M.erase x)
    tr f (insert x B) ∧
    (N f x = L.erase x ∪ M.erase x ∪ B) ∧
    Disjoint (L.erase x) (M.erase x) ∧
    Disjoint (L.erase x) B ∧
    Disjoint (M.erase x) B := by
  intro B
  set U := N f x \ L
  set A := M.erase x
  have hBdef : B = U \ A := rfl
  have hLx_sub : L.erase x ⊆ N f x := by
    intro y hy
    rw [Finset.mem_erase] at hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique L).mp hL).2 x hxL y hy.2 hy.1.symm⟩
  have hLM : L ∩ M = {x} := inter_tr_eq_singleton hf hL hM hne hxL hxM
  have hA_sub_U : A ⊆ U := by
    intro y hy
    rw [Finset.mem_erase] at hy
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique M).mp hM).2 x hxM y hy.2 hy.1.symm⟩, ?_⟩
    intro hyL
    have : y ∈ L ∩ M := Finset.mem_inter.mpr ⟨hyL, hy.2⟩
    rw [hLM, Finset.mem_singleton] at this
    exact hy.1 this
  have hNL : N f x ∩ L = L.erase x := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · intro ⟨hyN, hyL⟩
      exact ⟨fun h => not_mem_N_self x (h ▸ hyN), hyL⟩
    · intro ⟨hyx, hyL⟩
      exact ⟨hLx_sub (Finset.mem_erase.mpr ⟨hyx, hyL⟩), hyL⟩
  have hU_card : U.card = 22 := by
    have h := Finset.card_sdiff_add_card_inter (N f x) L
    change U.card + (N f x ∩ L).card = (N f x).card at h
    rw [hNL, card_N hf x, Finset.card_erase_of_mem hxL, hL.1] at h
    omega
  have hA_card : A.card = 11 := by
    rw [Finset.card_erase_of_mem hxM, hM.1]
  have hB_card : B.card = 11 := by
    have h := Finset.card_sdiff_add_card_eq_card hA_sub_U
    rw [← hBdef, hA_card, hU_card] at h
    omega
  have hregU : ∀ w ∈ U, (N f w ∩ U).card = 11 := by
    intro w hw
    rw [Finset.mem_sdiff] at hw
    have hwx : adj f w x := adj_symm (Finset.mem_filter.mp hw.1).2
    have hNwNx : (N f w ∩ N f x).card = 12 := card_N_inter hf w x hwx
    have hNwL : (N f w ∩ L).card = 2 := card_N_inter_tr hf hL hw.2
    have hxNwL : x ∈ N f w ∩ L :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩, hxL⟩
    have hNwLx : (N f w ∩ L.erase x).card = 1 := by
      have heq : N f w ∩ L.erase x = (N f w ∩ L).erase x := by
        ext z; simp [Finset.mem_erase, Finset.mem_inter, and_left_comm]
      rw [heq, Finset.card_erase_of_mem hxNwL, hNwL]
    have hpart : (N f w ∩ U) ∪ (N f w ∩ L.erase x) = N f w ∩ N f x := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨h1, hLx_sub (Finset.mem_erase.mpr ⟨h2, h3⟩)⟩
      · rintro ⟨h1, h2⟩
        by_cases hzL : z ∈ L
        · exact Or.inr ⟨h1, fun h => not_mem_N_self x (h ▸ h2), hzL⟩
        · exact Or.inl ⟨h1, h2, hzL⟩
    have hdisj : Disjoint (N f w ∩ U) (N f w ∩ L.erase x) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_erase] at hz1 hz2
      exact hz1.2.2 hz2.2.2
    have hsum : (N f w ∩ U).card + (N f w ∩ L.erase x).card = (N f w ∩ N f x).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart]
    rw [hNwLx, hNwNx] at hsum
    omega
  have hU_part : A ∪ B = U := Finset.union_sdiff_of_subset hA_sub_U
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
  have hdegAB : ∀ a ∈ A, (N f a ∩ B).card = 1 := by
    intro a ha
    have haU : a ∈ U := hA_sub_U ha
    have hNaA : N f a ∩ A = A.erase a := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · intro ⟨hzN, hzA⟩
        exact ⟨fun h => not_mem_N_self a (h ▸ hzN), hzA⟩
      · intro ⟨hza, hzA⟩
        have haM : a ∈ M := (Finset.mem_erase.mp ha).2
        have hzM : z ∈ M := (Finset.mem_erase.mp hzA).2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique M).mp hM).2 a haM z hzM hza.symm⟩, hzA⟩
    have hpart : (N f a ∩ A) ∪ (N f a ∩ B) = N f a ∩ U := by
      rw [← Finset.inter_union_distrib_left, hU_part]
    have hdisj : Disjoint (N f a ∩ A) (N f a ∩ B) :=
      hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : (N f a ∩ A).card + (N f a ∩ B).card = (N f a ∩ U).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart]
    rw [hNaA, Finset.card_erase_of_mem ha, hA_card, hregU a haU] at hsum
    omega
  have hdouble : ∑ b ∈ B, (N f b ∩ A).card = ∑ a ∈ A, (N f a ∩ B).card := by
    have lhs : ∑ b ∈ B, (N f b ∩ A).card = ∑ b ∈ B, ∑ a ∈ A, if adj f b a then 1 else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext a
      simp only [N, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    have rhs : ∑ a ∈ A, (N f a ∩ B).card = ∑ a ∈ A, ∑ b ∈ B, if adj f a b then 1 else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext b
      simp only [N, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    rw [lhs, rhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases h : adj f b a
    · simp [h, adj_symm h]
    · have h' : ¬ adj f a b := fun h2 => h (adj_symm h2)
      simp [h, h']
  have hsumB : ∑ b ∈ B, (N f b ∩ A).card = 11 := by
    rw [hdouble, Finset.sum_congr rfl fun a ha => hdegAB a ha]
    simp [hA_card]
  have hge1 : ∀ b ∈ B, 1 ≤ (N f b ∩ A).card := by
    intro b hb
    have hbU : b ∈ U := Finset.sdiff_subset hb
    have hpart : (N f b ∩ A) ∪ (N f b ∩ B) = N f b ∩ U := by
      rw [← Finset.inter_union_distrib_left, hU_part]
    have hdisj : Disjoint (N f b ∩ A) (N f b ∩ B) :=
      hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : (N f b ∩ A).card + (N f b ∩ B).card = (N f b ∩ U).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart]
    have hle10 : (N f b ∩ B).card ≤ 10 := by
      have hsub : N f b ∩ B ⊆ B.erase b := by
        intro z hz
        rw [Finset.mem_inter] at hz
        exact Finset.mem_erase.mpr ⟨fun h => not_mem_N_self b (h ▸ hz.1), hz.2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hb, hB_card])
    rw [hregU b hbU] at hsum
    omega
  have heq1 : ∀ b ∈ B, (N f b ∩ A).card = 1 := by
    intro b hb
    by_contra hne1
    have hge2 : 2 ≤ (N f b ∩ A).card := by have := hge1 b hb; omega
    have hsplit := Finset.add_sum_erase B (fun z => (N f z ∩ A).card) hb
    have hrest : (B.erase b).card ≤ ∑ z ∈ B.erase b, (N f z ∩ A).card := by
      calc (B.erase b).card = ∑ _z ∈ B.erase b, 1 := by simp
        _ ≤ ∑ z ∈ B.erase b, (N f z ∩ A).card :=
          Finset.sum_le_sum fun z hz => hge1 z (Finset.mem_of_mem_erase hz)
    rw [Finset.card_erase_of_mem hb, hB_card] at hrest
    omega
  have hBclique : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → adj f b1 b2 := by
    intro b1 hb1 b2 hb2 hne12
    have hb1U : b1 ∈ U := Finset.sdiff_subset hb1
    have hpart : (N f b1 ∩ A) ∪ (N f b1 ∩ B) = N f b1 ∩ U := by
      rw [← Finset.inter_union_distrib_left, hU_part]
    have hdisj : Disjoint (N f b1 ∩ A) (N f b1 ∩ B) :=
      hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : (N f b1 ∩ A).card + (N f b1 ∩ B).card = (N f b1 ∩ U).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart]
    rw [heq1 b1 hb1, hregU b1 hb1U] at hsum
    have hsub : N f b1 ∩ B ⊆ B.erase b1 := by
      intro z hz
      rw [Finset.mem_inter] at hz
      exact Finset.mem_erase.mpr ⟨fun h => not_mem_N_self b1 (h ▸ hz.1), hz.2⟩
    have heq : N f b1 ∩ B = B.erase b1 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hb1, hB_card]; omega)
    have hb2_mem : b2 ∈ N f b1 ∩ B := by rw [heq]; exact Finset.mem_erase.mpr ⟨hne12.symm, hb2⟩
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hb2_mem).1).2
  have hx_not_B : x ∉ B := fun hxB => (Finset.mem_sdiff.mp (Finset.sdiff_subset hxB)).2 hxL
  have htr : tr f (insert x B) := by
    rw [tr_iff_clique]
    refine ⟨by rw [Finset.card_insert_of_notMem hx_not_B, hB_card], ?_⟩
    intro u hu v hv huv
    rw [Finset.mem_insert] at hu hv
    rcases hu with rfl | huB <;> rcases hv with rfl | hvB
    · exact absurd rfl huv
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.sdiff_subset hvB)).1).2
    · exact adj_symm (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.sdiff_subset huB)).1).2
    · exact hBclique u huB v hvB huv
  have hNpart : N f x = L.erase x ∪ A ∪ B := by
    rw [Finset.union_assoc, hU_part]
    ext z
    simp only [Finset.mem_union, U, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · intro hz
      by_cases hzL : z ∈ L
      · exact Or.inl ⟨fun h => not_mem_N_self x (h ▸ hz), hzL⟩
      · exact Or.inr ⟨hz, hzL⟩
    · rintro (⟨hzx, hzL⟩ | ⟨hz, _⟩)
      · exact hLx_sub (Finset.mem_erase.mpr ⟨hzx, hzL⟩)
      · exact hz
  have hLA_disj : Disjoint (L.erase x) A := by
    rw [Finset.disjoint_left]
    intro y hyL hyA
    exact (Finset.mem_sdiff.mp (hA_sub_U hyA)).2 (Finset.mem_of_mem_erase hyL)
  have hLB_disj : Disjoint (L.erase x) B := by
    rw [Finset.disjoint_left]
    intro y hyL hyB
    exact (Finset.mem_sdiff.mp (Finset.sdiff_subset hyB)).2 (Finset.mem_of_mem_erase hyL)
  exact ⟨htr, hNpart, hLA_disj, hLB_disj, hAB_disj⟩

lemma disjoint_of_disjoint_tr {L D1 D2 : Finset P} (hL : tr f L) (hD1 : tr f D1) (hD2 : tr f D2)
    (hd1 : Disjoint D1 L) (hd2 : Disjoint D2 L) (hne : D1 ≠ D2) : Disjoint D1 D2 := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hpL : p ∉ L := Finset.disjoint_left.mp hd1 hp1
  obtain ⟨hT, _, _, _, _⟩ := mate_tr hf hD1 hD2 hne hp1 hp2
  set B := (N f p \ D1) \ (D2.erase p)
  set T := insert p B
  have hsub : N f p ∩ L ⊆ T ∩ L := by
    intro v hv
    rw [Finset.mem_inter] at hv ⊢
    refine ⟨Finset.mem_insert_of_mem ?_, hv.2⟩
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    refine ⟨⟨hv.1, fun hv1 => Finset.disjoint_left.mp hd1 hv1 hv.2⟩,
            fun hv2 => Finset.disjoint_left.mp hd2 (Finset.mem_of_mem_erase hv2) hv.2⟩
  have hge2 : 2 ≤ (T ∩ L).card := by
    rw [← card_N_inter_tr hf hL hpL]
    exact Finset.card_le_card hsub
  have hTL : T = L := by
    by_contra hneTL
    have hle1 := card_inter_tr_le_one hf hT hL hneTL
    omega
  exact hpL (hTL ▸ Finset.mem_insert_self p B)

lemma card_common_outside_tr {L : Finset P} (hL : tr f L) {u v : P}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) : ((N f u ∩ N f v) \ L).card = 2 := by
  have hadj : adj f u v := ((tr_iff_clique L).mp hL).2 u hu v hv huv
  have hinter : (N f u ∩ N f v) ∩ L = (L.erase u).erase v := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hwu, hwv⟩, hwL⟩
      exact ⟨fun h => not_mem_N_self v (h ▸ hwv), fun h => not_mem_N_self u (h ▸ hwu), hwL⟩
    · rintro ⟨hwv, hwu, hwL⟩
      exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique L).mp hL).2 u hu w hwL hwu.symm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique L).mp hL).2 v hv w hwL hwv.symm⟩⟩, hwL⟩
  have hcard_inter : ((N f u ∩ N f v) ∩ L).card = 10 := by
    rw [hinter, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
        Finset.card_erase_of_mem hu, hL.1]
  have h := Finset.card_sdiff_add_card_inter (N f u ∩ N f v) L
  rw [hcard_inter, card_N_inter hf u v hadj] at h
  omega

lemma card_fiber_subset {L A : Finset P} (hL : tr f L) (hA : A ⊆ L) :
    ((Finset.univ \ L).filter (fun p => N f p ∩ L ⊆ A)).card = A.card * (A.card - 1) := by
  set F := (Finset.univ \ L).filter (fun p => N f p ∩ L ⊆ A)
  let rel : P × P → P → Prop := fun uv p => p ∈ (N f uv.1 ∩ N f uv.2) \ L
  have hdouble :
      ∑ uv ∈ A.offDiag, (F.filter (rel uv)).card =
      ∑ p ∈ F, (A.offDiag.filter (fun uv => rel uv p)).card := by
    have h1 : ∀ uv ∈ A.offDiag, (F.filter (rel uv)).card =
        ∑ p ∈ F, if rel uv p then 1 else 0 := by
      intro uv _; rw [Finset.sum_boole, Nat.cast_id]
    have h2 : ∀ p ∈ F, (A.offDiag.filter (fun uv => rel uv p)).card =
        ∑ uv ∈ A.offDiag, if rel uv p then 1 else 0 := by
      intro p _; rw [Finset.sum_boole, Nat.cast_id]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have hlhs : ∀ uv ∈ A.offDiag, (F.filter (rel uv)).card = 2 := by
    intro uv huv
    rw [Finset.mem_offDiag] at huv
    have heq : F.filter (rel uv) = (N f uv.1 ∩ N f uv.2) \ L := by
      ext p
      simp only [Finset.mem_filter, F, rel, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_inter]
      constructor
      · intro h; exact h.2
      · rintro ⟨⟨hp1, hp2⟩, hpL⟩
        refine ⟨⟨hpL, ?_⟩, ⟨hp1, hp2⟩, hpL⟩
        have hsub : ({uv.1, uv.2} : Finset P) ⊆ N f p ∩ L := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨mem_N_comm.mp hp1, hA huv.1⟩
          · exact Finset.mem_inter.mpr ⟨mem_N_comm.mp hp2, hA huv.2.1⟩
        have heq2 : ({uv.1, uv.2} : Finset P) = N f p ∩ L :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair huv.2.2, card_N_inter_tr hf hL hpL])
        rw [← heq2]
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact huv.1
        · exact huv.2.1
    rw [heq]
    exact card_common_outside_tr hf hL (hA huv.1) (hA huv.2.1) huv.2.2
  have hrhs : ∀ p ∈ F, (A.offDiag.filter (fun uv => rel uv p)).card = 2 := by
    intro p hp
    simp only [F, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
    have heq : A.offDiag.filter (fun uv => rel uv p) = (N f p ∩ L).offDiag := by
      ext uv
      simp only [Finset.mem_filter, Finset.mem_offDiag, rel, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨⟨huA, hvA, huv⟩, ⟨hp1, hp2⟩, _⟩
        exact ⟨⟨mem_N_comm.mp hp1, hA huA⟩, ⟨mem_N_comm.mp hp2, hA hvA⟩, huv⟩
      · rintro ⟨⟨hp1, huL⟩, ⟨hp2, hvL⟩, huv⟩
        exact ⟨⟨hp.2 (Finset.mem_inter.mpr ⟨hp1, huL⟩),
                hp.2 (Finset.mem_inter.mpr ⟨hp2, hvL⟩), huv⟩,
               ⟨mem_N_comm.mp hp1, mem_N_comm.mp hp2⟩, hp.1⟩
    rw [heq, Finset.offDiag_card, card_N_inter_tr hf hL hp.1]
  rw [Finset.sum_congr rfl hlhs, Finset.sum_congr rfl hrhs] at hdouble
  simp only [Finset.sum_const, smul_eq_mul, Finset.offDiag_card] at hdouble
  have hmul : A.card * A.card - A.card = A.card * (A.card - 1) := by
    cases h : A.card with
    | zero => simp
    | succ k =>
      change (k + 1) * (k + 1) - (k + 1) = (k + 1) * k
      rw [Nat.mul_succ, Nat.add_sub_cancel]
  rw [hmul] at hdouble
  omega

/-- Helper: if a transversal `D` disjoint from `L` meets another transversal `T ≠ L` through `u ∈ L`
at `z`, then both neighbors of `z` in `L` belong to `Smax`. -/
lemma mem_Q_of_meet {L D T : Finset P} {u z : P}
    (hL : tr f L) (hD : tr f D) (hDL : Disjoint D L)
    (hT : tr f T) (hTL : T ≠ L) (huL : u ∈ L) (huT : u ∈ T) (hzD : z ∈ D) (hzT : z ∈ T) :
    z ∈ (Finset.univ \ L).filter (fun p => N f p ∩ L ⊆ L.filter (fun x => ∃ M, tr f M ∧ M ≠ L ∧ x ∈ M)) := by
  have hzL : z ∉ L := Finset.disjoint_left.mp hDL hzD
  have hTD : T ≠ D := fun h => Finset.disjoint_left.mp hDL (h ▸ huT) huL
  obtain ⟨hR, _, _, _, _⟩ := mate_tr hf hT hD hTD hzT hzD
  set R := insert z ((N f z \ T) \ (D.erase z))
  have hRL : R ≠ L := fun h => hzL (h ▸ Finset.mem_insert_self z _)
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzL⟩, ?_⟩
  intro v hv
  rw [Finset.mem_inter] at hv
  by_cases hvu : v = u
  · subst hvu
    exact Finset.mem_filter.mpr ⟨huL, T, hT, hTL, huT⟩
  · have hvT : v ∉ T := by
      intro hvT'
      have hvTL : v ∈ T ∩ L := Finset.mem_inter.mpr ⟨hvT', hv.2⟩
      rw [inter_tr_eq_singleton hf hT hL hTL huT huL, Finset.mem_singleton] at hvTL
      exact hvu hvTL
    have hvD : v ∉ D := fun hvD' => Finset.disjoint_left.mp hDL hvD' hv.2
    have hvR : v ∈ R := Finset.mem_insert_of_mem
      (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv.1, hvT⟩, fun h => hvD (Finset.mem_of_mem_erase h)⟩)
    exact Finset.mem_filter.mpr ⟨hv.2, R, hR, hRL, hvR⟩

omit hf in
/-- Helper: given 12 pairwise disjoint transversals, build an 11th orthogonal function `r`. -/
lemma exists_r_of_partition (P_fam : Finset (Finset P))
    (hcard : P_fam.card = 12)
    (htr : ∀ T ∈ P_fam, tr f T)
    (hdisj : Set.PairwiseDisjoint (P_fam : Set (Finset P)) id) :
    ∃ r : P → Fin 12, ∀ i, Function.Injective (fun x => (f i x, r x)) := by
  have hP_union : P_fam.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ T ∈ P_fam, (id T).card = 12 := fun T hT => (htr T hT).1
    rw [Finset.sum_congr rfl hterm]
    simp [hcard, P]
  have hcover : ∀ x : P, ∃ T ∈ P_fam, x ∈ T := by
    intro x
    have hx : x ∈ P_fam.biUnion id := by rw [hP_union]; exact Finset.mem_univ x
    simpa [Finset.mem_biUnion] using hx
  have hcard_sub : Fintype.card {T : Finset P // T ∈ P_fam} = 12 := by
    rw [Fintype.card_coe, hcard]
  let e : {T : Finset P // T ∈ P_fam} ≃ Fin 12 := Fintype.equivFinOfCardEq hcard_sub
  let r : P → Fin 12 := fun x =>
    e ⟨Classical.choose (hcover x), (Classical.choose_spec (hcover x)).1⟩
  refine ⟨r, fun i x y hxy => ?_⟩
  have hfi : f i x = f i y := congrArg Prod.fst hxy
  have hrx : r x = r y := congrArg Prod.snd hxy
  have hTeq : Classical.choose (hcover x) = Classical.choose (hcover y) :=
    congrArg Subtype.val (e.injective hrx)
  have hxT : x ∈ Classical.choose (hcover x) := (Classical.choose_spec (hcover x)).2
  have hyT : y ∈ Classical.choose (hcover x) := hTeq ▸ (Classical.choose_spec (hcover y)).2
  exact (htr _ (Classical.choose_spec (hcover x)).1).2 i hxT hyT hfi

noncomputable def SmaxOf (f : Fin 10 → P → Fin 12) (L : Finset P) : Finset P :=
  L.filter (fun x => ∃ M, tr f M ∧ M ≠ L ∧ x ∈ M)

noncomputable def QOf (f : Fin 10 → P → Fin 12) (L : Finset P) : Finset P :=
  (Finset.univ \ L).filter (fun p => N f p ∩ L ⊆ SmaxOf f L)

noncomputable def DFamOf (f : Fin 10 → P → Fin 12) (L : Finset P) : Finset (Finset P) :=
  Finset.univ.filter (fun D => tr f D ∧ Disjoint D L ∧ (D ∩ QOf f L).Nonempty)

lemma exists_two_other_tr {L : Finset P} (hL : tr f L) {u : P} (hu : u ∈ SmaxOf f L) :
    ∃ M1 M2, tr f M1 ∧ tr f M2 ∧ M1 ≠ L ∧ M2 ≠ L ∧ u ∈ M1 ∧ u ∈ M2 ∧
      N f u = L.erase u ∪ M1.erase u ∪ M2.erase u ∧
      Disjoint (L.erase u) (M1.erase u) ∧
      Disjoint (L.erase u) (M2.erase u) ∧
      Disjoint (M1.erase u) (M2.erase u) := by
  have huL : u ∈ L := (Finset.mem_filter.mp hu).1
  obtain ⟨M1, hM1tr, hM1ne, huM1⟩ := (Finset.mem_filter.mp hu).2
  let M2 := insert u ((N f u \ L) \ (M1.erase u))
  have hm := mate_tr hf hL hM1tr hM1ne.symm huL huM1
  have hM2tr : tr f M2 := hm.1
  have hu_not_B : u ∉ (N f u \ L) \ (M1.erase u) :=
    fun h => (Finset.mem_sdiff.mp (Finset.sdiff_subset h)).2 huL
  have herase : M2.erase u = (N f u \ L) \ (M1.erase u) := Finset.erase_insert hu_not_B
  rw [← herase] at hm
  have hM2ne : M2 ≠ L := by
    intro heq
    have hdisj := hm.2.2.2.1
    rw [heq] at hdisj
    have hcard : (L.erase u).card = 11 := by rw [Finset.card_erase_of_mem huL, hL.1]
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (L.erase u).card)
    exact Finset.disjoint_left.mp hdisj hy hy
  exact ⟨M1, M2, hM1tr, hM2tr, hM1ne, hM2ne, huM1, Finset.mem_insert_self u _,
    hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩

lemma exists_D_of_Q {L : Finset P} (hL : tr f L) {p : P} (hp : p ∈ QOf f L) :
    ∃ D ∈ DFamOf f L, p ∈ D := by
  simp only [QOf, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
  have hcard2 : (N f p ∩ L).card = 2 := card_N_inter_tr hf hL hp.1
  obtain ⟨u, v, huv, hNpL⟩ := Finset.card_eq_two.mp hcard2
  have huNpL : u ∈ N f p ∩ L := hNpL ▸ Finset.mem_insert_self u {v}
  have hvNpL : v ∈ N f p ∩ L := hNpL ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have huS : u ∈ SmaxOf f L := hp.2 huNpL
  have hvS : v ∈ SmaxOf f L := hp.2 hvNpL
  have hpNu : p ∈ N f u := mem_N_comm.mp (Finset.mem_inter.mp huNpL).1
  have hpNv : p ∈ N f v := mem_N_comm.mp (Finset.mem_inter.mp hvNpL).1
  have getT : ∀ {w : P}, w ∈ SmaxOf f L → p ∈ N f w →
      ∃ T, tr f T ∧ p ∈ T ∧ w ∈ T ∧ T ∩ L = {w} := by
    intro w hwS hpNw
    obtain ⟨M1, M2, h1, h2, h1ne, h2ne, hw1, hw2, hpart, _, _, _⟩ := exists_two_other_tr hf hL hwS
    rw [hpart] at hpNw
    simp only [Finset.mem_union] at hpNw
    have hwL : w ∈ L := (Finset.mem_filter.mp hwS).1
    rcases hpNw with (hpL' | hp1) | hp2
    · exact absurd (Finset.mem_of_mem_erase hpL') hp.1
    · exact ⟨M1, h1, Finset.mem_of_mem_erase hp1, hw1, inter_tr_eq_singleton hf h1 hL h1ne hw1 hwL⟩
    · exact ⟨M2, h2, Finset.mem_of_mem_erase hp2, hw2, inter_tr_eq_singleton hf h2 hL h2ne hw2 hwL⟩
  obtain ⟨T1, htr1, hp1, hu1, hT1L⟩ := getT huS hpNu
  obtain ⟨T2, htr2, hp2, hv2, hT2L⟩ := getT hvS hpNv
  have hT12 : T1 ≠ T2 := by
    intro h; subst h
    exact huv (Finset.singleton_injective (hT1L.symm.trans hT2L))
  obtain ⟨hD, _, _, _, _⟩ := mate_tr hf htr1 htr2 hT12 hp1 hp2
  set D := insert p ((N f p \ T1) \ (T2.erase p))
  have hDL : Disjoint D L := by
    rw [Finset.disjoint_left]
    intro w hwD hwL
    rw [Finset.mem_insert] at hwD
    rcases hwD with rfl | hwB
    · exact hp.1 hwL
    · simp only [Finset.mem_sdiff, Finset.mem_erase] at hwB
      have hwNpL : w ∈ N f p ∩ L := Finset.mem_inter.mpr ⟨hwB.1.1, hwL⟩
      rw [hNpL] at hwNpL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwNpL
      rcases hwNpL with rfl | rfl
      · exact hwB.1.2 hu1
      · exact hwB.2 ⟨fun h => hp.1 (h ▸ (Finset.mem_filter.mp hvS).1), hv2⟩
  refine ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD, hDL,
    ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_insert_self p _, ?_⟩⟩⟩, Finset.mem_insert_self p _⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp.1⟩, hp.2⟩

lemma card_DFam {L : Finset P} (hL : tr f L) {x0 : P} (hx0 : x0 ∈ SmaxOf f L) :
    (DFamOf f L).card = (SmaxOf f L).card - 1 := by
  have hx0L : x0 ∈ L := (Finset.mem_filter.mp hx0).1
  obtain ⟨M1, M2, hM1tr, hM2tr, hM1ne, hM2ne, hx0M1, hx0M2, hpart, _, _, hM12disj⟩ :=
    exists_two_other_tr hf hL hx0
  have hD_pw_disj : Set.PairwiseDisjoint (DFamOf f L : Set (Finset P)) id := by
    intro D1 hD1 D2 hD2 hne
    simp only [Finset.mem_coe, DFamOf, Finset.mem_filter, Finset.mem_univ, true_and] at hD1 hD2
    exact disjoint_of_disjoint_tr hf hL hD1.1 hD2.1 hD1.2.1 hD2.2.1 hne
  have hmeet : ∀ D ∈ DFamOf f L, ∃! z, z ∈ D ∩ M1.erase x0 := by
    intro D hD
    simp only [DFamOf, Finset.mem_filter, Finset.mem_univ, true_and] at hD
    have hx0D : x0 ∉ D := fun h => Finset.disjoint_left.mp hD.2.1 h hx0L
    have hNuD : (N f x0 ∩ D).card = 2 := card_N_inter_tr hf hD.1 hx0D
    have hsplit : (N f x0 ∩ D) = (D ∩ M1.erase x0) ∪ (D ∩ M2.erase x0) := by
      ext z
      rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, hpart]
      simp only [Finset.mem_union]
      constructor
      · rintro ⟨(hzL | hz1) | hz2, hzD⟩
        · exact absurd (Finset.mem_of_mem_erase hzL) (Finset.disjoint_left.mp hD.2.1 hzD)
        · exact Or.inl ⟨hzD, hz1⟩
        · exact Or.inr ⟨hzD, hz2⟩
      · rintro (⟨hzD, hz1⟩ | ⟨hzD, hz2⟩)
        · exact ⟨Or.inl (Or.inr hz1), hzD⟩
        · exact ⟨Or.inr hz2, hzD⟩
    have hdisj : Disjoint (D ∩ M1.erase x0) (D ∩ M2.erase x0) :=
      hM12disj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : (D ∩ M1.erase x0).card + (D ∩ M2.erase x0).card = 2 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, hNuD]
    have hD1 : D ≠ M1 := fun h => hx0D (h ▸ hx0M1)
    have hD2 : D ≠ M2 := fun h => hx0D (h ▸ hx0M2)
    have hle1 : (D ∩ M1.erase x0).card ≤ 1 :=
      (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset _ _))).trans
        (card_inter_tr_le_one hf hD.1 hM1tr hD1)
    have hle2 : (D ∩ M2.erase x0).card ≤ 1 :=
      (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset _ _))).trans
        (card_inter_tr_le_one hf hD.1 hM2tr hD2)
    have hcard1 : (D ∩ M1.erase x0).card = 1 := by omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
    exact ⟨z, hz ▸ Finset.mem_singleton_self z, fun w hw => by rw [hz, Finset.mem_singleton] at hw; exact hw⟩
  have h1 : (DFamOf f L).card = (M1 ∩ QOf f L).card := by
    refine Finset.card_bij (fun D hD => Classical.choose (hmeet D hD)) ?_ ?_ ?_
    · intro D hD
      have hspec : Classical.choose (hmeet D hD) ∈ D ∩ M1.erase x0 :=
        (Classical.choose_spec (hmeet D hD)).1
      rw [Finset.mem_inter] at hspec
      have hD' := (Finset.mem_filter.mp hD).2
      have hzM1 : Classical.choose (hmeet D hD) ∈ M1 := Finset.mem_of_mem_erase hspec.2
      exact Finset.mem_inter.mpr ⟨hzM1,
        mem_Q_of_meet hf hL hD'.1 hD'.2.1 hM1tr hM1ne hx0L hx0M1 hspec.1 hzM1⟩
    · intro D1 hD1 D2 hD2 heq
      have h1' : Classical.choose (hmeet D1 hD1) ∈ D1 ∩ M1.erase x0 := (Classical.choose_spec (hmeet D1 hD1)).1
      have h2' : Classical.choose (hmeet D2 hD2) ∈ D2 ∩ M1.erase x0 := (Classical.choose_spec (hmeet D2 hD2)).1
      rw [← heq] at h2'
      by_contra hne
      exact Finset.disjoint_left.mp (hD_pw_disj hD1 hD2 hne) (Finset.mem_inter.mp h1').1 (Finset.mem_inter.mp h2').1
    · intro z hz
      rw [Finset.mem_inter] at hz
      obtain ⟨D, hD, hzD⟩ := exists_D_of_Q hf hL hz.2
      have hzx0 : z ≠ x0 := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz.2).1).2 (h ▸ hx0L)
      refine ⟨D, hD, ?_⟩
      have huniq := (Classical.choose_spec (hmeet D hD)).2
      exact (huniq z (Finset.mem_inter.mpr ⟨hzD, Finset.mem_erase.mpr ⟨hzx0, hz.1⟩⟩)).symm
  have h2 : (M1 ∩ QOf f L).card = ((SmaxOf f L).erase x0).card := by
    have hex_w : ∀ v ∈ (SmaxOf f L).erase x0, ∃! w, w ∈ (N f v ∩ M1).erase x0 := by
      intro v hv
      rw [Finset.mem_erase] at hv
      have hvL : v ∈ L := (Finset.mem_filter.mp hv.2).1
      have hvM1 : v ∉ M1 := by
        intro h
        have hvLM : v ∈ M1 ∩ L := Finset.mem_inter.mpr ⟨h, hvL⟩
        rw [inter_tr_eq_singleton hf hM1tr hL hM1ne hx0M1 hx0L, Finset.mem_singleton] at hvLM
        exact hv.1 hvLM
      have hcard2 : (N f v ∩ M1).card = 2 := card_N_inter_tr hf hM1tr hvM1
      have hx0_mem : x0 ∈ N f v ∩ M1 := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique L).mp hL).2 v hvL x0 hx0L hv.1⟩, hx0M1⟩
      have hcard1 : ((N f v ∩ M1).erase x0).card = 1 := by
        rw [Finset.card_erase_of_mem hx0_mem, hcard2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
      exact ⟨w, hw ▸ Finset.mem_singleton_self w, fun z hz => by rw [hw, Finset.mem_singleton] at hz; exact hz⟩
    symm
    refine Finset.card_bij (fun v hv => Classical.choose (hex_w v hv)) ?_ ?_ ?_
    · intro v hv
      have hspec : Classical.choose (hex_w v hv) ∈ (N f v ∩ M1).erase x0 :=
        (Classical.choose_spec (hex_w v hv)).1
      set w := Classical.choose (hex_w v hv)
      simp only [Finset.mem_erase, Finset.mem_inter] at hspec
      have hwL : w ∉ L := by
        intro hwL'
        have hwLM : w ∈ M1 ∩ L := Finset.mem_inter.mpr ⟨hspec.2.2, hwL'⟩
        rw [inter_tr_eq_singleton hf hM1tr hL hM1ne hx0M1 hx0L, Finset.mem_singleton] at hwLM
        exact hspec.1 hwLM
      have hvL : v ∈ L := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).1
      have hsub : ({x0, v} : Finset P) ⊆ N f w ∩ L := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy
        · rw [hy]
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique M1).mp hM1tr).2 w hspec.2.2 x0 hx0M1 hspec.1⟩, hx0L⟩
        · rw [hy]
          exact Finset.mem_inter.mpr ⟨mem_N_comm.mp hspec.2.1, hvL⟩
      have heq2 : ({x0, v} : Finset P) = N f w ∩ L :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair (Finset.mem_erase.mp hv).1.symm, card_N_inter_tr hf hL hwL])
      refine Finset.mem_inter.mpr ⟨hspec.2.2, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwL⟩, ?_⟩⟩
      rw [← heq2]
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy | hy
      · rw [hy]; exact hx0
      · rw [hy]; exact Finset.mem_of_mem_erase hv
    · intro v1 hv1 v2 hv2 heq
      have h1' : Classical.choose (hex_w v1 hv1) ∈ (N f v1 ∩ M1).erase x0 := (Classical.choose_spec (hex_w v1 hv1)).1
      have h2' : Classical.choose (hex_w v2 hv2) ∈ (N f v2 ∩ M1).erase x0 := (Classical.choose_spec (hex_w v2 hv2)).1
      set w := Classical.choose (hex_w v1 hv1)
      rw [← heq] at h2'
      simp only [Finset.mem_erase, Finset.mem_inter] at h1' h2'
      have hwL : w ∉ L := by
        intro hwL'
        have hwLM : w ∈ M1 ∩ L := Finset.mem_inter.mpr ⟨h1'.2.2, hwL'⟩
        rw [inter_tr_eq_singleton hf hM1tr hL hM1ne hx0M1 hx0L, Finset.mem_singleton] at hwLM
        exact h1'.1 hwLM
      have hv1L : v1 ∈ L := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv1)).1
      have hv2L : v2 ∈ L := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv2)).1
      have hx0_mem : x0 ∈ N f w ∩ L := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique M1).mp hM1tr).2 w h1'.2.2 x0 hx0M1 h1'.1⟩, hx0L⟩
      have hv1_mem : v1 ∈ (N f w ∩ L).erase x0 :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv1).1, Finset.mem_inter.mpr ⟨mem_N_comm.mp h1'.2.1, hv1L⟩⟩
      have hv2_mem : v2 ∈ (N f w ∩ L).erase x0 :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv2).1, Finset.mem_inter.mpr ⟨mem_N_comm.mp h2'.2.1, hv2L⟩⟩
      have hcard1 : ((N f w ∩ L).erase x0).card = 1 := by
        rw [Finset.card_erase_of_mem hx0_mem, card_N_inter_tr hf hL hwL]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
      rw [hy, Finset.mem_singleton] at hv1_mem hv2_mem
      exact hv1_mem.trans hv2_mem.symm
    · intro w hw
      rw [Finset.mem_inter] at hw
      have hwQ := Finset.mem_filter.mp hw.2
      have hwL : w ∉ L := (Finset.mem_sdiff.mp hwQ.1).2
      have hwx0 : w ≠ x0 := fun h => hwL (h ▸ hx0L)
      have hx0_mem : x0 ∈ N f w ∩ L := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((tr_iff_clique M1).mp hM1tr).2 w hw.1 x0 hx0M1 hwx0⟩, hx0L⟩
      have hcard1 : ((N f w ∩ L).erase x0).card = 1 := by
        rw [Finset.card_erase_of_mem hx0_mem, card_N_inter_tr hf hL hwL]
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard1
      have hv_mem : v ∈ (N f w ∩ L).erase x0 := hv_eq ▸ Finset.mem_singleton_self v
      rw [Finset.mem_erase] at hv_mem
      have hvS : v ∈ (SmaxOf f L).erase x0 := Finset.mem_erase.mpr ⟨hv_mem.1, hwQ.2 hv_mem.2⟩
      refine ⟨v, hvS, ?_⟩
      have huniq := (Classical.choose_spec (hex_w v hvS)).2
      exact (huniq w (Finset.mem_erase.mpr ⟨hwx0, Finset.mem_inter.mpr ⟨mem_N_comm.mp (Finset.mem_inter.mp hv_mem.2).1, hw.1⟩⟩)).symm
  rw [h1, h2, Finset.card_erase_of_mem hx0]

lemma D_sdiff_Q_props {L D : Finset P} (hL : tr f L) (hD : D ∈ DFamOf f L) :
    D \ QOf f L ⊆ (Finset.univ \ L).filter (fun p => N f p ∩ L ⊆ L \ SmaxOf f L) ∧
    (D \ QOf f L).card = 12 - (SmaxOf f L).card := by
  have hD' := (Finset.mem_filter.mp hD).2
  have hno_Smax : ∀ w ∈ D \ QOf f L, Disjoint (N f w) (SmaxOf f L) := by
    intro w hw
    rw [Finset.mem_sdiff] at hw
    rw [Finset.disjoint_left]
    intro u huN huS
    have huL : u ∈ L := (Finset.mem_filter.mp huS).1
    have hwL : w ∉ L := Finset.disjoint_left.mp hD'.2.1 hw.1
    have hwNu : w ∈ N f u := mem_N_comm.mp huN
    obtain ⟨M1, M2, h1, h2, h1ne, h2ne, hu1, hu2, hpart, _, _, _⟩ := exists_two_other_tr hf hL huS
    rw [hpart] at hwNu
    simp only [Finset.mem_union] at hwNu
    rcases hwNu with (hwL' | hw1) | hw2
    · exact hwL (Finset.mem_of_mem_erase hwL')
    · exact hw.2 (mem_Q_of_meet hf hL hD'.1 hD'.2.1 h1 h1ne huL hu1 hw.1 (Finset.mem_of_mem_erase hw1))
    · exact hw.2 (mem_Q_of_meet hf hL hD'.1 hD'.2.1 h2 h2ne huL hu2 hw.1 (Finset.mem_of_mem_erase hw2))
  have hsubF0 : D \ QOf f L ⊆ (Finset.univ \ L).filter (fun p => N f p ∩ L ⊆ L \ SmaxOf f L) := by
    intro w hw
    have hwD : w ∈ D := (Finset.mem_sdiff.mp hw).1
    have hwL : w ∉ L := Finset.disjoint_left.mp hD'.2.1 hwD
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwL⟩, ?_⟩
    intro v hv
    rw [Finset.mem_inter] at hv
    exact Finset.mem_sdiff.mpr ⟨hv.2, fun hvS => Finset.disjoint_left.mp (hno_Smax w hw) hv.1 hvS⟩
  have hdouble : ∑ u ∈ SmaxOf f L, (N f u ∩ D).card = ∑ w ∈ D, (N f w ∩ SmaxOf f L).card := by
    have h1 : ∀ u ∈ SmaxOf f L, (N f u ∩ D).card = ∑ w ∈ D, if adj f u w then 1 else 0 := by
      intro u _
      rw [Finset.sum_boole, Nat.cast_id]
      apply congrArg Finset.card
      ext w
      simp only [N, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    have h2 : ∀ w ∈ D, (N f w ∩ SmaxOf f L).card = ∑ u ∈ SmaxOf f L, if adj f w u then 1 else 0 := by
      intro w _
      rw [Finset.sum_boole, Nat.cast_id]
      apply congrArg Finset.card
      ext u
      simp only [N, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases h : adj f u w
    · simp [h, adj_symm h]
    · have h' : ¬ adj f w u := fun h2 => h (adj_symm h2)
      simp [h, h']
  have hlhs : ∑ u ∈ SmaxOf f L, (N f u ∩ D).card = 2 * (SmaxOf f L).card := by
    have : ∀ u ∈ SmaxOf f L, (N f u ∩ D).card = 2 := by
      intro u hu
      have huD : u ∉ D := fun h => Finset.disjoint_left.mp hD'.2.1 h (Finset.mem_filter.mp hu).1
      exact card_N_inter_tr hf hD'.1 huD
    rw [Finset.sum_congr rfl this]
    simp [mul_comm]
  have hrhs : ∑ w ∈ D, (N f w ∩ SmaxOf f L).card = 2 * (D ∩ QOf f L).card := by
    have hsplit : D = (D \ QOf f L) ∪ (D ∩ QOf f L) := (Finset.sdiff_union_inter D (QOf f L)).symm
    have hdisj : Disjoint (D \ QOf f L) (D ∩ QOf f L) := Finset.disjoint_sdiff_inter D (QOf f L)
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj]
    have hQterm : ∀ w ∈ D ∩ QOf f L, (N f w ∩ SmaxOf f L).card = 2 := by
      intro w hw
      rw [Finset.mem_inter] at hw
      have hwQ := Finset.mem_filter.mp hw.2
      have hwL : w ∉ L := (Finset.mem_sdiff.mp hwQ.1).2
      have heq : N f w ∩ SmaxOf f L = N f w ∩ L := by
        ext u
        simp only [Finset.mem_inter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (Finset.mem_filter.mp h2).1⟩,
               fun ⟨h1, h2⟩ => ⟨h1, hwQ.2 (Finset.mem_inter.mpr ⟨h1, h2⟩)⟩⟩
      rw [heq]
      exact card_N_inter_tr hf hL hwL
    have h0term : ∀ w ∈ D \ QOf f L, (N f w ∩ SmaxOf f L).card = 0 := by
      intro w hw
      exact Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (hno_Smax w hw))
    rw [Finset.sum_congr rfl hQterm, Finset.sum_congr rfl h0term]
    simp [mul_comm]
  have hDQ : (D ∩ QOf f L).card = (SmaxOf f L).card := by omega
  have hcard_sdiff : (D \ QOf f L).card = 12 - (SmaxOf f L).card := by
    have h := Finset.card_sdiff_add_card_inter D (QOf f L)
    rw [hDQ, hD'.1.1] at h
    omega
  exact ⟨hsubF0, hcard_sdiff⟩

omit hf in
lemma nat_bound_aux {s : ℕ} (h7 : 7 ≤ s) (h12 : s ≤ 12)
    (hineq : (s - 1) * (12 - s) ≤ (12 - s - 1) * (12 - s)) : s = 12 := by
  by_contra hlt
  have hcancel : s - 1 ≤ 12 - s - 1 := Nat.le_of_mul_le_mul_right hineq (by omega)
  omega

lemma card_Smax_eq_12
    (L S : Finset P) (hL : tr f L) (hSL : S ⊆ L) (hScard : S.card = 7)
    (hS : ∀ x ∈ S, ∃ M, tr f M ∧ M ≠ L ∧ x ∈ M) :
    (SmaxOf f L).card = 12 := by
  have hS_sub : S ⊆ SmaxOf f L := fun x hx => Finset.mem_filter.mpr ⟨hSL hx, hS x hx⟩
  have hSmax_ge7 : 7 ≤ (SmaxOf f L).card := by rw [← hScard]; exact Finset.card_le_card hS_sub
  have hSmax_le12 : (SmaxOf f L).card ≤ 12 := by
    rw [← hL.1]; exact Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (SmaxOf f L).card)
  have hD_card : (DFamOf f L).card = (SmaxOf f L).card - 1 := card_DFam hf hL hx0
  have hD_pw_disj : Set.PairwiseDisjoint (DFamOf f L : Set (Finset P)) id := by
    intro D1 hD1 D2 hD2 hne
    simp only [Finset.mem_coe, DFamOf, Finset.mem_filter, Finset.mem_univ, true_and] at hD1 hD2
    exact disjoint_of_disjoint_tr hf hL hD1.1 hD2.1 hD1.2.1 hD2.2.1 hne
  let F0 : Finset P := (Finset.univ \ L).filter (fun p => N f p ∩ L ⊆ L \ SmaxOf f L)
  have hF0_card : F0.card = (12 - (SmaxOf f L).card) * (12 - (SmaxOf f L).card - 1) := by
    have h := card_fiber_subset hf hL (Finset.sdiff_subset : L \ SmaxOf f L ⊆ L)
    have hSmax_sub : SmaxOf f L ⊆ L := Finset.filter_subset _ L
    have hsdiff_card : (L \ SmaxOf f L).card = 12 - (SmaxOf f L).card := by
      have hadd := Finset.card_sdiff_add_card_eq_card hSmax_sub
      rw [hL.1] at hadd
      omega
    rw [hsdiff_card] at h
    exact h
  have hbi_disj : Set.PairwiseDisjoint (DFamOf f L : Set (Finset P)) (fun D => D \ QOf f L) := by
    intro D1 hD1 D2 hD2 hne
    exact (hD_pw_disj hD1 hD2 hne).mono Finset.sdiff_subset Finset.sdiff_subset
  have hbi_sub : (DFamOf f L).biUnion (fun D => D \ QOf f L) ⊆ F0 :=
    Finset.biUnion_subset.mpr fun D hD => (D_sdiff_Q_props hf hL hD).1
  have hineq : ((SmaxOf f L).card - 1) * (12 - (SmaxOf f L).card) ≤
      (12 - (SmaxOf f L).card - 1) * (12 - (SmaxOf f L).card) := by
    have hle := Finset.card_le_card hbi_sub
    rw [Finset.card_biUnion hbi_disj, hF0_card, mul_comm (12 - (SmaxOf f L).card)] at hle
    have hsum : ∑ D ∈ DFamOf f L, (D \ QOf f L).card =
        ((SmaxOf f L).card - 1) * (12 - (SmaxOf f L).card) := by
      rw [Finset.sum_congr rfl fun D hD => (D_sdiff_Q_props hf hL hD).2]
      rw [Finset.sum_const, smul_eq_mul, hD_card]
    rwa [hsum] at hle
  exact nat_bound_aux hSmax_ge7 hSmax_le12 hineq

theorem main
    (L S : Finset P) (hL : tr f L) (hSL : S ⊆ L) (hScard : S.card = 7)
    (hS : ∀ x ∈ S, ∃ M, tr f M ∧ M ≠ L ∧ x ∈ M) :
    ∃ r : P → Fin 12, ∀ i, Function.Injective (fun x => (f i x, r x)) := by
  have hSmax_eq12 : (SmaxOf f L).card = 12 := card_Smax_eq_12 hf L S hL hSL hScard hS
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (SmaxOf f L).card)
  have hD_card : (DFamOf f L).card = 11 := by rw [card_DFam hf hL hx0, hSmax_eq12]
  have hD_pw_disj : Set.PairwiseDisjoint (DFamOf f L : Set (Finset P)) id := by
    intro D1 hD1 D2 hD2 hne
    simp only [Finset.mem_coe, DFamOf, Finset.mem_filter, Finset.mem_univ, true_and] at hD1 hD2
    exact disjoint_of_disjoint_tr hf hL hD1.1 hD2.1 hD1.2.1 hD2.2.1 hne
  let P_fam : Finset (Finset P) := insert L (DFamOf f L)
  have hL_not_D : L ∉ DFamOf f L := by
    intro hLD
    have hdisj := (Finset.mem_filter.mp hLD).2.2.1
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hL.1]; omega : 0 < L.card)
    exact Finset.disjoint_left.mp hdisj hx hx
  have hP_card : P_fam.card = 12 := by
    rw [Finset.card_insert_of_notMem hL_not_D, hD_card]
  have hP_tr : ∀ T ∈ P_fam, tr f T := by
    intro T hT
    rw [Finset.mem_insert] at hT
    rcases hT with rfl | hTD
    · exact hL
    · exact (Finset.mem_filter.mp hTD).2.1
  have hP_disj : Set.PairwiseDisjoint (P_fam : Set (Finset P)) id := by
    intro T1 hT1 T2 hT2 hne
    simp only [Finset.mem_coe, P_fam, Finset.mem_insert] at hT1 hT2
    rcases hT1 with rfl | h1 <;> rcases hT2 with rfl | h2
    · exact absurd rfl hne
    · exact (Finset.mem_filter.mp h2).2.2.1.symm
    · exact (Finset.mem_filter.mp h1).2.2.1
    · exact hD_pw_disj h1 h2 hne
  exact exists_r_of_partition P_fam hP_card hP_tr hP_disj

end Net

end Erdos723R2H1R1H2

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1.H2 :=
  fun _ hf L S hL hSL hScard hS => Erdos723R2H1R1H2.main hf L S hL hSL hScard hS

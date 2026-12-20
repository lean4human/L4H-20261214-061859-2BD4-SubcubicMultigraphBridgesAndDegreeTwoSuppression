import Mathlib
import Target

open SimpleGraph

private lemma sym2_exists_eq {α : Type*} (z : Sym2 α) : ∃ u v : α, z = s(u, v) :=
  Sym2.ind (fun u v => ⟨u, v, rfl⟩) z

private noncomputable def mgOther {n : ℕ} (G : CubicMultigraph n)
    {e : Fin G.edgeCount} {v : Fin n} (hv : v ∈ G.endpoints e) : Fin n :=
  Sym2.Mem.other hv

private lemma mgRetainedGraph_adj_iff {n : ℕ} (G : CubicMultigraph n)
    (D : Finset (Fin G.edgeCount)) (u v : Fin n) :
    (mgRetainedGraph G D).Adj u v ↔
      u ≠ v ∧ ∃ e : Fin G.edgeCount, e ∉ D ∧ G.endpoints e = s(u, v) := by
  unfold mgRetainedGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, hEq⟩, hne⟩
    exact ⟨hne, e, he, hEq⟩
  · rintro ⟨hne, e, he, hEq⟩
    exact ⟨⟨e, he, hEq⟩, hne⟩

private lemma mgLoopless_ne_of_endpoints {n : ℕ} (G : CubicMultigraph n)
    (hloop : mgLoopless G) {e : Fin G.edgeCount} {u v : Fin n}
    (he : G.endpoints e = s(u, v)) : u ≠ v := by
  intro h
  subst h
  have hd := hloop e
  rw [he] at hd
  exact hd (Sym2.mk_isDiag_iff.mpr rfl)

private lemma mgRetainedDegree_empty {n : ℕ} (G : CubicMultigraph n) (v : Fin n) :
    mgRetainedDegree G ∅ v = mgDegree G v := by
  simp [mgRetainedDegree, mgDegree]

private lemma mg_other_mem_ne {n : ℕ} (G : CubicMultigraph n) (hloop : mgLoopless G)
    {e : Fin G.edgeCount} {v : Fin n} (hv : v ∈ G.endpoints e) :
    mgOther G hv ≠ v := by
  intro h
  have hs : s(v, mgOther G hv) = G.endpoints e := Sym2.other_spec hv
  rw [h] at hs
  exact mgLoopless_ne_of_endpoints G hloop hs.symm rfl

private lemma mg_endpoints_eq_other {n : ℕ} (G : CubicMultigraph n)
    {e : Fin G.edgeCount} {v : Fin n} (hv : v ∈ G.endpoints e) :
    G.endpoints e = s(v, mgOther G hv) :=
  (Sym2.other_spec hv).symm

private lemma mg_other_eq_of_endpoints {n : ℕ} (G : CubicMultigraph n)
    {e : Fin G.edgeCount} {u v : Fin n} (he : G.endpoints e = s(u, v))
    (hu : u ∈ G.endpoints e) : mgOther G hu = v := by
  have hs : s(u, mgOther G hu) = s(u, v) := (Sym2.other_spec hu).trans he
  exact Sym2.congr_right.mp hs

private lemma exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (v : Fin n) : ∃ w : Fin n, w ≠ v := by
  by_cases h0 : v = ⟨0, by omega⟩
  · refine ⟨⟨1, by omega⟩, ?_⟩
    rw [h0]
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩

private lemma mg_deg_ge_two {n : ℕ} (G : CubicMultigraph n) (hn : 3 ≤ n)
    (hec : mgEdgeConnected G 2) (v : Fin n) :
    2 ≤ mgDegree G v := by
  by_contra hlt
  have hle : mgDegree G v ≤ 1 := by omega
  let S : Finset (Fin G.edgeCount) := Finset.univ.filter (fun e => v ∈ G.endpoints e)
  have hScard : S.card < 2 := Nat.lt_of_le_of_lt hle (by omega)
  have hconn := hec S hScard
  rcases exists_ne_fin (by omega) v with ⟨w, hw⟩
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact hw rfl
  | @cons _ u _ hadj _ =>
    rw [mgRetainedGraph_adj_iff] at hadj
    rcases hadj with ⟨_, e, heS, heq⟩
    have hvmem : v ∈ G.endpoints e := by rw [heq]; exact Sym2.mem_mk_left v u
    exact heS (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hvmem⟩)

private lemma mg_kconn_to_edgeConn {n : ℕ} (G : CubicMultigraph n) (hn : 3 ≤ n)
    (hloop : mgLoopless G) (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hk : graphKConnected (mgRetainedGraph G ∅) 2) :
    mgEdgeConnected G 2 := by
  intro deleted hcard
  have hle : deleted.card ≤ 1 := Nat.lt_succ_iff.mp hcard
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]
    exact hconn0
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    rcases sym2_exists_eq (G.endpoints e) with ⟨u, v, heq⟩
    have huv : u ≠ v := mgLoopless_ne_of_endpoints G hloop heq
    have hG1_uv : (mgRetainedGraph G {e}).Reachable u v := by
      have hexw : ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
        have hlt : ({u, v} : Finset (Fin n)).card < Fintype.card (Fin n) := by
          rw [Fintype.card_fin]
          exact lt_of_le_of_lt Finset.card_le_two (by omega)
        obtain ⟨w, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨w, ?_, ?_⟩
        · intro h; exact hw.2 (by simp [h])
        · intro h; exact hw.2 (by simp [h])
      rcases hexw with ⟨w, hwu, hwv⟩
      let Uv : Set (Fin n) := (({v} : Finset (Fin n)) : Set (Fin n))ᶜ
      have hconn_v := hk.2 {v} (by simp)
      have hu_mem : u ∈ Uv := by simp [Uv, huv]
      have hw_mem_v : w ∈ Uv := by simp [Uv, hwv]
      obtain ⟨p1⟩ := hconn_v ⟨u, hu_mem⟩ ⟨w, hw_mem_v⟩
      have hp1 : (mgRetainedGraph G {e}).Reachable u w := by
        have lift : ∀ {a b : Uv},
            ((mgRetainedGraph G ∅).induce Uv).Walk a b →
            (mgRetainedGraph G {e}).Reachable a.val b.val := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hadj _ ih =>
            have hadj' : (mgRetainedGraph G ∅).Adj x.val y.val := hadj
            rw [mgRetainedGraph_adj_iff] at hadj'
            rcases hadj' with ⟨hxy, e', _, heq'⟩
            have hne_e : e' ≠ e := by
              intro hEqe
              subst hEqe
              have hvmem : v ∈ s(x.val, y.val) := by
                rw [← heq', heq]
                exact Sym2.mem_mk_right u v
              rcases Sym2.mem_iff.mp hvmem with hvx | hvy
              · exact x.prop (by simp [hvx])
              · exact y.prop (by simp [hvy])
            have hstep : (mgRetainedGraph G {e}).Adj x.val y.val := by
              rw [mgRetainedGraph_adj_iff]
              exact ⟨hxy, e', by simp [hne_e], heq'⟩
            exact hstep.reachable.trans ih
        exact lift p1
      let Uu : Set (Fin n) := (({u} : Finset (Fin n)) : Set (Fin n))ᶜ
      have hconn_u := hk.2 {u} (by simp)
      have hw_mem_u : w ∈ Uu := by simp [Uu, hwu]
      have hv_mem : v ∈ Uu := by simp [Uu, huv.symm]
      obtain ⟨p2⟩ := hconn_u ⟨w, hw_mem_u⟩ ⟨v, hv_mem⟩
      have hp2 : (mgRetainedGraph G {e}).Reachable w v := by
        have lift : ∀ {a b : Uu},
            ((mgRetainedGraph G ∅).induce Uu).Walk a b →
            (mgRetainedGraph G {e}).Reachable a.val b.val := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hadj _ ih =>
            have hadj' : (mgRetainedGraph G ∅).Adj x.val y.val := hadj
            rw [mgRetainedGraph_adj_iff] at hadj'
            rcases hadj' with ⟨hxy, e', _, heq'⟩
            have hne_e : e' ≠ e := by
              intro hEqe
              subst hEqe
              have humem : u ∈ s(x.val, y.val) := by
                rw [← heq', heq]
                exact Sym2.mem_mk_left u v
              rcases Sym2.mem_iff.mp humem with hux | huy
              · exact x.prop (by simp [hux])
              · exact y.prop (by simp [huy])
            have hstep : (mgRetainedGraph G {e}).Adj x.val y.val := by
              rw [mgRetainedGraph_adj_iff]
              exact ⟨hxy, e', by simp [hne_e], heq'⟩
            exact hstep.reachable.trans ih
        exact lift p2
      exact hp1.trans hp2
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨p⟩ := hconn0 a b
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj _ ih =>
      rw [mgRetainedGraph_adj_iff] at hadj
      rcases hadj with ⟨hxy, e', _, heq'⟩
      by_cases hEqe : e' = e
      · subst hEqe
        have hs : s(x, y) = s(u, v) := heq'.symm.trans heq
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hG1_uv.trans ih
        · exact hG1_uv.symm.trans ih
      · have hstep : (mgRetainedGraph G {e}).Adj x y := by
          rw [mgRetainedGraph_adj_iff]
          exact ⟨hxy, e', by simp [hEqe], heq'⟩
        exact hstep.reachable.trans ih

private lemma walk_crosses_set {V : Type*} {G : SimpleGraph V} {P : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ P) (hb : b ∉ P) :
    ∃ x y : V, x ∈ P ∧ y ∉ P ∧ G.Adj x y := by
  induction p with
  | nil => exact absurd ha hb
  | @cons u v w hadj tail ih =>
    by_cases hv : v ∈ P
    · exact ih hv hb
    · exact ⟨u, v, ha, hv, hadj⟩

private lemma mg_edgeConn_to_kconn {n : ℕ} (G : CubicMultigraph n) (hn : 3 ≤ n)
    (hdeg : ∀ v, mgDegree G v ≤ 3)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hec : mgEdgeConnected G 2) :
    graphKConnected (mgRetainedGraph G ∅) 2 := by
  classical
  refine ⟨by omega, fun S hS => ?_⟩
  have hle : S.card ≤ 1 := Nat.lt_succ_iff.mp hS
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]
    let U0 : Set (Fin n) := ((∅ : Finset (Fin n)) : Set (Fin n))ᶜ
    have : Nonempty U0 := ⟨⟨⟨0, by omega⟩, by simp [U0]⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨p⟩ := hconn0 a.val b.val
    have lift : ∀ {x y : Fin n}, (mgRetainedGraph G ∅).Walk x y →
        ((mgRetainedGraph G ∅).induce U0).Reachable
          ⟨x, by simp [U0]⟩ ⟨y, by simp [U0]⟩ := by
      intro x y q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v w hadj _ ih =>
        have hstep : ((mgRetainedGraph G ∅).induce U0).Adj
            ⟨u, by simp [U0]⟩ ⟨v, by simp [U0]⟩ := hadj
        exact hstep.reachable.trans ih
    exact lift p
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    let Uv : Set (Fin n) := (({v} : Finset (Fin n)) : Set (Fin n))ᶜ
    let H := (mgRetainedGraph G ∅).induce Uv
    rcases exists_ne_fin (by omega) v with ⟨a, ha⟩
    have ha' : a ∈ Uv := by simp [Uv, ha]
    have : Nonempty Uv := ⟨⟨a, ha'⟩⟩
    let A : Set (Fin n) := {x | ∃ hx : x ∈ Uv, H.Reachable ⟨a, ha'⟩ ⟨x, hx⟩}
    have hall : ∀ b : Uv, H.Reachable ⟨a, ha'⟩ b := by
      intro b
      by_contra hnb
      let EA : Finset (Fin G.edgeCount) :=
        Finset.univ.filter (fun e => ∃ x ∈ A, G.endpoints e = s(v, x))
      let EB : Finset (Fin G.edgeCount) :=
        Finset.univ.filter (fun e => ∃ x, x ≠ v ∧ x ∉ A ∧ G.endpoints e = s(v, x))
      have hdisj : Disjoint EA EB := by
        rw [Finset.disjoint_left]
        intro e heA heB
        rcases (Finset.mem_filter.mp heA).2 with ⟨x, hxA, hxeq⟩
        rcases (Finset.mem_filter.mp heB).2 with ⟨y, _, hyA, hyeq⟩
        have hxy : x = y := Sym2.congr_right.mp (hxeq.symm.trans hyeq)
        exact hyA (hxy ▸ hxA)
      have hsub : EA ∪ EB ⊆ Finset.univ.filter (fun e => v ∈ G.endpoints e) := by
        intro e he
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ e, ?_⟩
        rcases Finset.mem_union.mp he with heA | heB
        · rcases (Finset.mem_filter.mp heA).2 with ⟨x, _, hxeq⟩
          rw [hxeq]; exact Sym2.mem_mk_left v x
        · rcases (Finset.mem_filter.mp heB).2 with ⟨x, _, _, hxeq⟩
          rw [hxeq]; exact Sym2.mem_mk_left v x
      have hsum : EA.card + EB.card ≤ 3 := by
        have h1 : (EA ∪ EB).card = EA.card + EB.card := Finset.card_union_of_disjoint hdisj
        have h2 : (EA ∪ EB).card ≤ mgDegree G v := Finset.card_le_card hsub
        have h3 : mgDegree G v ≤ 3 := hdeg v
        omega
      have haA : a ∈ A := ⟨ha', SimpleGraph.Reachable.refl _⟩
      have hvA : v ∉ A := by
        rintro ⟨hv', _⟩
        exact hv' (by simp)
      by_cases hEA : EA.card < 2
      · have hconnEA := hec EA hEA
        obtain ⟨p⟩ := hconnEA a v
        obtain ⟨x, y, hxA, hyA, hadj⟩ := walk_crosses_set p haA hvA
        rw [mgRetainedGraph_adj_iff] at hadj
        rcases hadj with ⟨hxy, e, heEA, heq⟩
        by_cases hyv : y = v
        · subst hyv
          have he_in : e ∈ EA := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ e, x, hxA, heq.trans Sym2.eq_swap⟩
          exact heEA he_in
        · have hy' : y ∈ Uv := by simp [Uv, hyv]
          rcases hxA with ⟨hx', hreach⟩
          have hstep : H.Adj ⟨x, hx'⟩ ⟨y, hy'⟩ := by
            show (mgRetainedGraph G ∅).Adj x y
            rw [mgRetainedGraph_adj_iff]
            exact ⟨hxy, e, by simp, heq⟩
          exact hyA ⟨hy', hreach.trans hstep.reachable⟩
      · have hEB : EB.card < 2 := by omega
        have hconnEB := hec EB hEB
        let B : Set (Fin n) := {x | x ≠ v ∧ x ∉ A}
        have hbB : b.val ∈ B := by
          refine ⟨fun h => b.prop (by simp [Uv, h]), fun hbA => hnb ?_⟩
          rcases hbA with ⟨hb', hr⟩
          exact hr
        have hvB : v ∉ B := fun h => h.1 rfl
        obtain ⟨p⟩ := hconnEB b.val v
        obtain ⟨x, y, hxB, hyB, hadj⟩ := walk_crosses_set p hbB hvB
        rw [mgRetainedGraph_adj_iff] at hadj
        rcases hadj with ⟨hxy, e, heEB, heq⟩
        by_cases hyv : y = v
        · subst hyv
          have he_in : e ∈ EB := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ e, x, hxB.1, hxB.2, heq.trans Sym2.eq_swap⟩
          exact heEB he_in
        · have hyA : y ∈ A := by
            by_contra hynA
            exact hyB ⟨hyv, hynA⟩
          have hx' : x ∈ Uv := by simp [Uv, hxB.1]
          rcases hyA with ⟨hy', hreach⟩
          have hstep : H.Adj ⟨y, hy'⟩ ⟨x, hx'⟩ := by
            show (mgRetainedGraph G ∅).Adj y x
            rw [mgRetainedGraph_adj_iff]
            exact ⟨hxy.symm, e, by simp, heq.trans Sym2.eq_swap⟩
          exact hxB.2 ⟨hx', hreach.trans hstep.reachable⟩
    exact ⟨fun x y => (hall x).symm.trans (hall y)⟩

-- Part 2: Degree-two suppression via darts and deterministic stepping

private abbrev MgDart {n : ℕ} (G : CubicMultigraph n) :=
  {p : Fin n × Fin G.edgeCount // p.1 ∈ G.endpoints p.2}

private noncomputable def mgDartRev {n : ℕ} (G : CubicMultigraph n) (d : MgDart G) : MgDart G :=
  ⟨(mgOther G d.prop, d.val.2), by
    rw [mg_endpoints_eq_other G d.prop]
    exact Sym2.mem_mk_right _ _⟩

private lemma mgDartRev_rev {n : ℕ} (G : CubicMultigraph n) (d : MgDart G) :
    mgDartRev G (mgDartRev G d) = d := by
  apply Subtype.ext
  apply Prod.ext
  · change mgOther G (mgDartRev G d).prop = d.val.1
    have h1 : G.endpoints d.val.2 = s(d.val.1, mgOther G d.prop) := mg_endpoints_eq_other G d.prop
    have h2 : G.endpoints (mgDartRev G d).val.2 = s(mgOther G d.prop, d.val.1) :=
      h1.trans Sym2.eq_swap
    exact mg_other_eq_of_endpoints G h2 (mgDartRev G d).prop
  · rfl

private lemma mgDartRev_ne {n : ℕ} (G : CubicMultigraph n) (hloop : mgLoopless G)
    (d : MgDart G) : mgDartRev G d ≠ d := by
  intro h
  have hv : mgOther G d.prop = d.val.1 := congrArg (fun x => x.val.1) h
  exact mg_other_mem_ne G hloop d.prop hv

private lemma exists_unique_other_edge {n : ℕ} (G : CubicMultigraph n) {v : Fin n}
    (hdeg : mgDegree G v = 2) {e : Fin G.edgeCount} (he : v ∈ G.endpoints e) :
    ∃! e' : Fin G.edgeCount, e' ≠ e ∧ v ∈ G.endpoints e' := by
  let S := Finset.univ.filter (fun x => v ∈ G.endpoints x)
  have hScard : S.card = 2 := hdeg
  have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
  have herase : (S.erase e).card = 1 := by
    rw [Finset.card_erase_of_mem heS, hScard]
  obtain ⟨e', he'eq⟩ := Finset.card_eq_one.mp herase
  refine ⟨e', ?_, ?_⟩
  · have hm : e' ∈ S.erase e := by rw [he'eq]; exact Finset.mem_singleton_self e'
    exact ⟨(Finset.mem_erase.mp hm).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2⟩
  · intro x ⟨hne, hmem⟩
    have hm : x ∈ S.erase e := Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem⟩⟩
    rw [he'eq] at hm
    exact Finset.mem_singleton.mp hm

private noncomputable def mgDartTurn {n : ℕ} (G : CubicMultigraph n) (d : MgDart G) : MgDart G := by
  classical
  exact if h : mgDegree G d.val.1 = 2 then
    let e' := (exists_unique_other_edge G h d.prop).choose
    ⟨(d.val.1, e'), (exists_unique_other_edge G h d.prop).choose_spec.1.2⟩
  else d

private lemma mgDartTurn_edge_ne {n : ℕ} (G : CubicMultigraph n) {d : MgDart G}
    (h : mgDegree G d.val.1 = 2) : (mgDartTurn G d).val.2 ≠ d.val.2 := by
  unfold mgDartTurn
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (exists_unique_other_edge G h d.prop).choose_spec.1.1

private lemma mgDartTurn_vertex {n : ℕ} (G : CubicMultigraph n) (d : MgDart G) :
    (mgDartTurn G d).val.1 = d.val.1 := by
  unfold mgDartTurn
  split_ifs <;> rfl

private lemma mgDartTurn_eq_of_deg2 {n : ℕ} (G : CubicMultigraph n) {d : MgDart G}
    (h : mgDegree G d.val.1 = 2) {e : Fin G.edgeCount} (hne : e ≠ d.val.2)
    (hmem : d.val.1 ∈ G.endpoints e) : (mgDartTurn G d).val.2 = e := by
  have heq : (mgDartTurn G d).val.2 = (exists_unique_other_edge G h d.prop).choose := by
    unfold mgDartTurn
    rw [dite_eq_left_of_eq_true (eq_true h)]
  rw [heq]
  exact ((exists_unique_other_edge G h d.prop).choose_spec.2 e ⟨hne, hmem⟩).symm

private lemma mgDartTurn_turn {n : ℕ} (G : CubicMultigraph n) (d : MgDart G) :
    mgDartTurn G (mgDartTurn G d) = d := by
  by_cases h : mgDegree G d.val.1 = 2
  · have hv : (mgDartTurn G d).val.1 = d.val.1 := mgDartTurn_vertex G d
    have h2 : mgDegree G (mgDartTurn G d).val.1 = 2 := by rw [hv]; exact h
    apply Subtype.ext
    apply Prod.ext
    · rw [mgDartTurn_vertex, hv]
    · exact mgDartTurn_eq_of_deg2 G h2 (mgDartTurn_edge_ne G h).symm (by rw [hv]; exact d.prop)
  · unfold mgDartTurn
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]

private noncomputable def mgDartStep {n : ℕ} (G : CubicMultigraph n) (d : MgDart G) : MgDart G :=
  mgDartTurn G (mgDartRev G d)

private lemma mgDartStep_inj {n : ℕ} (G : CubicMultigraph n) :
    Function.Injective (mgDartStep G) := by
  intro d1 d2 h
  unfold mgDartStep at h
  have h1 : mgDartRev G d1 = mgDartRev G d2 := by
    have := congrArg (mgDartTurn G) h
    rwa [mgDartTurn_turn, mgDartTurn_turn] at this
  have h2 := congrArg (mgDartRev G) h1
  rwa [mgDartRev_rev, mgDartRev_rev] at h2

private lemma mgDartStep_rev {n : ℕ} (G : CubicMultigraph n) (d : MgDart G) :
    mgDartStep G (mgDartRev G (mgDartStep G d)) = mgDartRev G d := by
  unfold mgDartStep
  rw [mgDartRev_rev, mgDartTurn_turn]

private lemma mgDartStep_iter_hits_deg3 {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : MgDart G) :
    ∃ k : ℕ, mgDegree G (mgDartRev G ((mgDartStep G)^[k] d)).val.1 = 3 := by
  classical
  by_contra hno
  push Not at hno
  have hall2 : ∀ k : ℕ, mgDegree G (mgDartRev G ((mgDartStep G)^[k] d)).val.1 = 2 := by
    intro k
    rcases hdeg23 (mgDartRev G ((mgDartStep G)^[k] d)).val.1 with h2 | h3
    · exact h2
    · exact absurd h3 (hno k)
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (mgDartStep G)^[k] d)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hper : (mgDartStep G)^[j - i] d = d := by
    have hcomp : (mgDartStep G)^[i] ((mgDartStep G)^[j - i] d) = (mgDartStep G)^[i] d := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
      exact hEq.symm
    exact (mgDartStep_inj G).iterate i hcomp
  set p := j - i
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hlt
  let Vc : Set (Fin n) := {v | ∃ k : ℕ, ((mgDartStep G)^[k] d).val.1 = v}
  have hVc_deg2 : ∀ v ∈ Vc, mgDegree G v = 2 := by
    rintro v ⟨k, rfl⟩
    by_cases hk : k = 0
    · subst hk
      rw [Function.iterate_zero_apply, ← hper]
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
      rw [hp1, Function.iterate_succ_apply']
      unfold mgDartStep
      rw [mgDartTurn_vertex]
      exact hall2 (p - 1)
    · have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)).symm
      rw [hk1, Function.iterate_succ_apply']
      unfold mgDartStep
      rw [mgDartTurn_vertex]
      exact hall2 (k - 1)
  have hVc_nonempty : d.val.1 ∈ Vc := ⟨0, rfl⟩
  rcases hex3 with ⟨v3, hv3⟩
  have hv3_not : v3 ∉ Vc := fun h => by
    have := hVc_deg2 v3 h
    omega
  obtain ⟨w⟩ := hconn0 d.val.1 v3
  obtain ⟨x, y, hxVc, hyVc, hadj⟩ := walk_crosses_set w hVc_nonempty hv3_not
  rcases hxVc with ⟨k, rfl⟩
  rw [mgRetainedGraph_adj_iff] at hadj
  rcases hadj with ⟨_, e, _, heq⟩
  have hx_deg2 : mgDegree G ((mgDartStep G)^[k] d).val.1 = 2 := hVc_deg2 _ ⟨k, rfl⟩
  set k' := k + p - 1
  have hk'_succ : (mgDartStep G)^[k' + 1] d = (mgDartStep G)^[k] d := by
    have hk'eq : k' + 1 = k + p := Nat.sub_add_cancel (by omega)
    rw [hk'eq, Function.iterate_add_apply, hper]
  set dk := (mgDartStep G)^[k] d
  set dprev := mgDartRev G ((mgDartStep G)^[k'] d)
  have hdk_eq : dk = mgDartTurn G dprev := by
    have hstep_eq : mgDartStep G ((mgDartStep G)^[k'] d) = dk := by
      rw [← Function.iterate_succ_apply' (mgDartStep G) k' d, Nat.succ_eq_add_one, hk'_succ]
    exact hstep_eq.symm
  have hdprev_v : dprev.val.1 = dk.val.1 := by
    rw [hdk_eq, mgDartTurn_vertex]
  have he_mem : dk.val.1 ∈ G.endpoints e := by rw [heq]; exact Sym2.mem_mk_left _ _
  have he_cases : e = dk.val.2 ∨ e = dprev.val.2 := by
    by_cases h1 : e = dprev.val.2
    · exact Or.inr h1
    · left
      have hturn := mgDartTurn_eq_of_deg2 G (by rw [hdprev_v]; exact hx_deg2) h1 (by rw [hdprev_v]; exact he_mem)
      rw [← hdk_eq] at hturn
      exact hturn.symm
  rcases he_cases with rfl | rfl
  · have hy_eq : y = (mgDartStep G dk).val.1 := by
      unfold mgDartStep
      rw [mgDartTurn_vertex]
      exact (mg_other_eq_of_endpoints G heq dk.prop).symm
    exact hyVc ⟨k + 1, by rw [Function.iterate_succ_apply']; exact hy_eq.symm⟩
  · have hy_eq : y = ((mgDartStep G)^[k'] d).val.1 := by
      have hrev : mgDartRev G dprev = (mgDartStep G)^[k'] d := mgDartRev_rev G _
      have heq2 : G.endpoints dprev.val.2 = s(dprev.val.1, y) := by rw [hdprev_v]; exact heq
      have ho := mg_other_eq_of_endpoints G heq2 dprev.prop
      have hrv : (mgDartRev G dprev).val.1 = mgOther G dprev.prop := rfl
      rw [← ho, ← hrv, hrev]
    exact hyVc ⟨k', hy_eq.symm⟩

private noncomputable def mgRouteSteps {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : MgDart G) : ℕ := by
  classical
  exact Nat.find (mgDartStep_iter_hits_deg3 G hconn0 hdeg23 hex3 d)

private lemma mgRouteSteps_spec {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : MgDart G) :
    mgDegree G (mgDartRev G ((mgDartStep G)^[mgRouteSteps G hconn0 hdeg23 hex3 d] d)).val.1 = 3 := by
  classical
  exact Nat.find_spec (mgDartStep_iter_hits_deg3 G hconn0 hdeg23 hex3 d)

private lemma mgRouteSteps_lt_deg2 {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : MgDart G) {k : ℕ} (hk : k < mgRouteSteps G hconn0 hdeg23 hex3 d) :
    mgDegree G (mgDartRev G ((mgDartStep G)^[k] d)).val.1 = 2 := by
  classical
  have hne : mgDegree G (mgDartRev G ((mgDartStep G)^[k] d)).val.1 ≠ 3 :=
    Nat.find_min (mgDartStep_iter_hits_deg3 G hconn0 hdeg23 hex3 d) hk
  rcases hdeg23 _ with h2 | h3
  · exact h2
  · exact absurd h3 hne

private lemma mgDart_iter_vertex_eq {n : ℕ} (G : CubicMultigraph n)
    (d : MgDart G) (k : ℕ) :
    ((mgDartStep G)^[k + 1] d).val.1 = (mgDartRev G ((mgDartStep G)^[k] d)).val.1 := by
  rw [Function.iterate_succ_apply']
  unfold mgDartStep
  rw [mgDartTurn_vertex]

private lemma mgDart_iter_deg2_of_pos_le {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : MgDart G) {k : ℕ} (hk0 : 0 < k) (hkle : k ≤ mgRouteSteps G hconn0 hdeg23 hex3 d) :
    mgDegree G ((mgDartStep G)^[k] d).val.1 = 2 := by
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk0).symm
  rw [hk1, mgDart_iter_vertex_eq]
  exact mgRouteSteps_lt_deg2 G hconn0 hdeg23 hex3 d (by omega)

private abbrev V3Dart {n : ℕ} (G : CubicMultigraph n) :=
  {d : MgDart G // mgDegree G d.val.1 = 3}

private noncomputable def mgDartOpp {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : V3Dart G) : V3Dart G :=
  ⟨mgDartRev G ((mgDartStep G)^[mgRouteSteps G hconn0 hdeg23 hex3 d.val] d.val),
   mgRouteSteps_spec G hconn0 hdeg23 hex3 d.val⟩

private lemma mgDart_rev_step_iter {n : ℕ} (G : CubicMultigraph n)
    (d : MgDart G) (s : ℕ) :
    ∀ k ≤ s, (mgDartStep G)^[k] (mgDartRev G ((mgDartStep G)^[s] d)) =
      mgDartRev G ((mgDartStep G)^[s - k] d) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hks
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hks)]
    have hsub : s - k = (s - (k + 1)) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply', mgDartStep_rev]

private lemma mgRouteSteps_opp {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : V3Dart G) :
    mgRouteSteps G hconn0 hdeg23 hex3 (mgDartOpp G hconn0 hdeg23 hex3 d).val =
      mgRouteSteps G hconn0 hdeg23 hex3 d.val := by
  classical
  set s := mgRouteSteps G hconn0 hdeg23 hex3 d.val
  set d' := mgDartOpp G hconn0 hdeg23 hex3 d
  have hhit : mgDegree G (mgDartRev G ((mgDartStep G)^[s] d'.val)).val.1 = 3 := by
    have h1 := mgDart_rev_step_iter G d.val s s le_rfl
    change mgDegree G (mgDartRev G ((mgDartStep G)^[s] (mgDartRev G ((mgDartStep G)^[s] d.val)))).val.1 = 3
    rw [h1, Nat.sub_self, Function.iterate_zero_apply, mgDartRev_rev]
    exact d.prop
  have hle : mgRouteSteps G hconn0 hdeg23 hex3 d'.val ≤ s :=
    Nat.find_min' (mgDartStep_iter_hits_deg3 G hconn0 hdeg23 hex3 d'.val) hhit
  by_contra hne
  have hlt : mgRouteSteps G hconn0 hdeg23 hex3 d'.val < s := lt_of_le_of_ne hle hne
  set t := mgRouteSteps G hconn0 hdeg23 hex3 d'.val
  have h3 : mgDegree G (mgDartRev G ((mgDartStep G)^[t] d'.val)).val.1 = 3 :=
    mgRouteSteps_spec G hconn0 hdeg23 hex3 d'.val
  have h1 := mgDart_rev_step_iter G d.val s t (le_of_lt hlt)
  change mgDegree G (mgDartRev G ((mgDartStep G)^[t] (mgDartRev G ((mgDartStep G)^[s] d.val)))).val.1 = 3 at h3
  rw [h1, mgDartRev_rev] at h3
  have h2 := mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 d.val (by omega : 0 < s - t) (Nat.sub_le s t)
  omega

private lemma mgDartOpp_opp {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : V3Dart G) :
    mgDartOpp G hconn0 hdeg23 hex3 (mgDartOpp G hconn0 hdeg23 hex3 d) = d := by
  apply Subtype.ext
  change mgDartRev G ((mgDartStep G)^[mgRouteSteps G hconn0 hdeg23 hex3 (mgDartOpp G hconn0 hdeg23 hex3 d).val]
    (mgDartOpp G hconn0 hdeg23 hex3 d).val) = d.val
  rw [mgRouteSteps_opp]
  change mgDartRev G ((mgDartStep G)^[mgRouteSteps G hconn0 hdeg23 hex3 d.val]
    (mgDartRev G ((mgDartStep G)^[mgRouteSteps G hconn0 hdeg23 hex3 d.val] d.val))) = d.val
  rw [mgDart_rev_step_iter G d.val _ _ le_rfl, Nat.sub_self, Function.iterate_zero_apply, mgDartRev_rev]

private lemma mgDart_same_edge_cases {n : ℕ} (G : CubicMultigraph n) {x y : MgDart G}
    (heq : x.val.2 = y.val.2) : x = y ∨ x = mgDartRev G y := by
  have hmem : x.val.1 ∈ G.endpoints y.val.2 := by rw [← heq]; exact x.prop
  rw [mg_endpoints_eq_other G y.prop] at hmem
  rcases Sym2.mem_iff.mp hmem with hv1 | hv2
  · left; exact Subtype.ext (Prod.ext hv1 heq)
  · right; exact Subtype.ext (Prod.ext hv2 heq)

private lemma mgDart_iter_edges_inj {n : ℕ} (G : CubicMultigraph n) (hloop : mgLoopless G)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : V3Dart G) {i j : ℕ}
    (hi : i ≤ mgRouteSteps G hconn0 hdeg23 hex3 d.val)
    (hj : j ≤ mgRouteSteps G hconn0 hdeg23 hex3 d.val)
    (heq : ((mgDartStep G)^[i] d.val).val.2 = ((mgDartStep G)^[j] d.val).val.2) :
    i = j := by
  set s := mgRouteSteps G hconn0 hdeg23 hex3 d.val
  have hdart_inj : ∀ a b, a ≤ s → b ≤ s →
      (mgDartStep G)^[a] d.val = (mgDartStep G)^[b] d.val → a = b := by
    intro a b ha hb hEq
    wlog hle : a ≤ b generalizing a b
    · exact (this b a hb ha hEq.symm (le_of_not_ge hle)).symm
    by_contra hne
    have hlt : a < b := lt_of_le_of_ne hle hne
    have h0 : d.val = (mgDartStep G)^[b - a] d.val := by
      have hcomp : (mgDartStep G)^[a] d.val = (mgDartStep G)^[a] ((mgDartStep G)^[b - a] d.val) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle]
        exact hEq
      exact (mgDartStep_inj G).iterate a hcomp
    have h2 := mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 d.val (Nat.sub_pos_of_lt hlt) (by omega)
    rw [← h0] at h2
    have h3 := d.prop
    omega
  have hno_rev : ∀ k a b, b - a = k → a ≤ b → b ≤ s →
      (mgDartStep G)^[b] d.val ≠ mgDartRev G ((mgDartStep G)^[a] d.val) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b hdiff hab hbs hEq
      rcases k with _ | _ | k'
      · have heqab : a = b := by omega
        subst heqab
        exact mgDartRev_ne G hloop _ hEq.symm
      · have hba : b = a + 1 := by omega
        subst hba
        rw [Function.iterate_succ_apply'] at hEq
        unfold mgDartStep at hEq
        have ha_lt : a < s := by omega
        have hdeg2 := mgRouteSteps_lt_deg2 G hconn0 hdeg23 hex3 d.val ha_lt
        have hne_e := mgDartTurn_edge_ne G hdeg2
        exact hne_e (congrArg (fun x => x.val.2) hEq)
      · have h1 : (mgDartStep G)^[b - 1] d.val = mgDartRev G ((mgDartStep G)^[a + 1] d.val) := by
          have hb1 : b = (b - 1) + 1 := by omega
          have hstep : mgDartStep G ((mgDartStep G)^[b - 1] d.val) = mgDartRev G ((mgDartStep G)^[a] d.val) := by
            rw [← Function.iterate_succ_apply' (mgDartStep G) (b - 1) d.val, Nat.succ_eq_add_one, ← hb1]
            exact hEq
          have hrev := congrArg (fun x => mgDartRev G (mgDartTurn G x)) hstep
          have hL : mgDartRev G (mgDartTurn G (mgDartStep G ((mgDartStep G)^[b - 1] d.val))) =
              (mgDartStep G)^[b - 1] d.val := by
            unfold mgDartStep
            rw [mgDartTurn_turn, mgDartRev_rev]
          rw [hL] at hrev
          rw [hrev, Function.iterate_succ_apply']
          rfl
        exact ih k' (by omega) (a + 1) (b - 1) (by omega) (by omega) (by omega) h1
  rcases mgDart_same_edge_cases G heq with h1 | h2
  · exact hdart_inj i j hi hj h1
  · by_cases hle : i ≤ j
    · have h2' : (mgDartStep G)^[j] d.val = mgDartRev G ((mgDartStep G)^[i] d.val) := by
        rw [h2, mgDartRev_rev]
      exact absurd h2' (hno_rev (j - i) i j rfl hle hj)
    · exact absurd h2 (hno_rev (i - j) j i rfl (le_of_not_ge hle) hi)

private lemma mgDartOpp_ne {n : ℕ} (G : CubicMultigraph n) (hloop : mgLoopless G)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : V3Dart G) :
    mgDartOpp G hconn0 hdeg23 hex3 d ≠ d := by
  intro h
  have hval : mgDartRev G ((mgDartStep G)^[mgRouteSteps G hconn0 hdeg23 hex3 d.val] d.val) = d.val :=
    congrArg Subtype.val h
  have heq : ((mgDartStep G)^[mgRouteSteps G hconn0 hdeg23 hex3 d.val] d.val).val.2 =
      ((mgDartStep G)^[0] d.val).val.2 := by
    simpa [mgDartRev] using congrArg (fun x => x.val.2) hval
  have h0 : mgRouteSteps G hconn0 hdeg23 hex3 d.val = 0 :=
    mgDart_iter_edges_inj G hloop hconn0 hdeg23 hex3 d le_rfl (Nat.zero_le _) heq
  rw [h0, Function.iterate_zero_apply] at hval
  exact mgDartRev_ne G hloop d.val hval

private lemma mgDartOpp_vertex_ne {n : ℕ} (G : CubicMultigraph n) (hloop : mgLoopless G)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hec : mgEdgeConnected G 2)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : V3Dart G) :
    (mgDartOpp G hconn0 hdeg23 hex3 d).val.val.1 ≠ d.val.val.1 := by
  classical
  intro hv_eq
  set s := mgRouteSteps G hconn0 hdeg23 hex3 d.val
  set v := d.val.val.1
  set d' := mgDartOpp G hconn0 hdeg23 hex3 d
  have hne_d : d' ≠ d := mgDartOpp_ne G hloop hconn0 hdeg23 hex3 d
  have hne_e : d'.val.val.2 ≠ d.val.val.2 := by
    intro heq
    exact hne_d (Subtype.ext (Subtype.ext (Prod.ext hv_eq heq)))
  let Ev := Finset.univ.filter (fun e => v ∈ G.endpoints e)
  have hEv_card : Ev.card = 3 := d.prop
  have he1 : d.val.val.2 ∈ Ev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.val.prop⟩
  have he2 : d'.val.val.2 ∈ Ev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hv_eq]; exact d'.val.prop⟩
  have hsub2 : ({d.val.val.2, d'.val.val.2} : Finset (Fin G.edgeCount)) ⊆ Ev := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact he1
    · rw [Finset.mem_singleton.mp hx']; exact he2
  have hrem_card : (Ev \ {d.val.val.2, d'.val.val.2}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub2, hEv_card, Finset.card_pair (Ne.symm hne_e)]
  obtain ⟨e3, he3_eq⟩ := Finset.card_eq_one.mp hrem_card
  have he3_mem : e3 ∈ Ev \ {d.val.val.2, d'.val.val.2} := by
    rw [he3_eq]; exact Finset.mem_singleton_self e3
  have he3_v : v ∈ G.endpoints e3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he3_mem).1).2
  have he3_ne1 : e3 ≠ d.val.val.2 := fun h => (Finset.mem_sdiff.mp he3_mem).2 (by simp [h])
  have he3_ne2 : e3 ≠ d'.val.val.2 := fun h => (Finset.mem_sdiff.mp he3_mem).2 (by simp [h])
  let C : Set (Fin n) := {x | ∃ k ≤ s, ((mgDartStep G)^[k] d.val).val.1 = x}
  have hvC : v ∈ C := ⟨0, Nat.zero_le _, rfl⟩
  have hC_closed : ∀ x ∈ C, ∀ e : Fin G.edgeCount, e ≠ e3 → x ∈ G.endpoints e →
      ∀ y : Fin n, G.endpoints e = s(x, y) → y ∈ C := by
    intro x hxC e hee3 hxe y hxy
    by_cases hxv : x = v
    · subst hxv
      have heEv : e ∈ Ev := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hxe⟩
      have he_pair : e = d.val.val.2 ∨ e = d'.val.val.2 := by
        by_contra hnot
        push Not at hnot
        have hm : e ∈ Ev \ {d.val.val.2, d'.val.val.2} :=
          Finset.mem_sdiff.mpr ⟨heEv, by simp [hnot.1, hnot.2]⟩
        rw [he3_eq] at hm
        exact hee3 (Finset.mem_singleton.mp hm)
      rcases he_pair with rfl | rfl
      · by_cases hs0 : s = 0
        · have hy : y = (mgDartRev G d.val).val.1 := (mg_other_eq_of_endpoints G hxy d.val.prop).symm
          have hrv : (mgDartRev G d.val).val.1 = v := by
            have : (mgDartRev G ((mgDartStep G)^[s] d.val)).val.1 = v := hv_eq
            simpa [hs0] using this
          rw [hy, hrv]; exact hvC
        · have hy : y = ((mgDartStep G)^[1] d.val).val.1 := by
            rw [mgDart_iter_vertex_eq, Function.iterate_zero_apply]
            exact (mg_other_eq_of_endpoints G hxy d.val.prop).symm
          exact ⟨1, by omega, hy.symm⟩
      · have hy : y = ((mgDartStep G)^[s] d.val).val.1 := by
          have hrev := mgDartRev_rev G ((mgDartStep G)^[s] d.val)
          have h1 : G.endpoints d'.val.val.2 = s(d'.val.val.1, y) := by rw [hv_eq]; exact hxy
          have ho := mg_other_eq_of_endpoints G h1 d'.val.prop
          have h2 : (mgDartRev G d'.val).val.1 = mgOther G d'.val.prop := rfl
          have h3 : mgDartRev G d'.val = (mgDartStep G)^[s] d.val := hrev
          rw [← ho, ← h2, h3]
        exact ⟨s, le_rfl, hy.symm⟩
    · rcases hxC with ⟨k, hks, rfl⟩
      have hk0 : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        subst this
        exact hxv rfl
      set dk := (mgDartStep G)^[k] d.val
      set dprev := mgDartRev G ((mgDartStep G)^[k - 1] d.val)
      have hdk_eq : dk = mgDartTurn G dprev := by
        have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk0).symm
        have hstep_eq : mgDartStep G ((mgDartStep G)^[k - 1] d.val) = dk := by
          rw [← Function.iterate_succ_apply' (mgDartStep G) (k - 1) d.val, Nat.succ_eq_add_one, ← hk1]
        exact hstep_eq.symm
      have hdprev_v : dprev.val.1 = dk.val.1 := by rw [hdk_eq, mgDartTurn_vertex]
      have hx_deg2 : mgDegree G dk.val.1 = 2 := mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 d.val hk0 hks
      have he_cases : e = dk.val.2 ∨ e = dprev.val.2 := by
        by_cases h1 : e = dprev.val.2
        · exact Or.inr h1
        · left
          have hturn := mgDartTurn_eq_of_deg2 G (by rw [hdprev_v]; exact hx_deg2) h1 (by rw [hdprev_v]; exact hxe)
          rw [← hdk_eq] at hturn
          exact hturn.symm
      rcases he_cases with rfl | rfl
      · by_cases hks_eq : k = s
        · have hy : y = (mgDartRev G dk).val.1 := (mg_other_eq_of_endpoints G hxy dk.prop).symm
          have hrv : (mgDartRev G dk).val.1 = v := by
            change (mgDartRev G ((mgDartStep G)^[k] d.val)).val.1 = v
            rw [hks_eq]; exact hv_eq
          rw [hy, hrv]; exact hvC
        · have hy : y = ((mgDartStep G)^[k + 1] d.val).val.1 := by
            rw [mgDart_iter_vertex_eq]
            exact (mg_other_eq_of_endpoints G hxy dk.prop).symm
          exact ⟨k + 1, by omega, hy.symm⟩
      · have hy : y = ((mgDartStep G)^[k - 1] d.val).val.1 := by
          have hrev : mgDartRev G dprev = (mgDartStep G)^[k - 1] d.val := mgDartRev_rev G _
          have heq2 : G.endpoints dprev.val.2 = s(dprev.val.1, y) := by rw [hdprev_v]; exact hxy
          have ho := mg_other_eq_of_endpoints G heq2 dprev.prop
          have h2 : (mgDartRev G dprev).val.1 = mgOther G dprev.prop := rfl
          rw [← ho, ← h2, hrev]
        exact ⟨k - 1, by omega, hy.symm⟩
  let y3 := mgOther G he3_v
  have hy3_ne : y3 ≠ v := mg_other_mem_ne G hloop he3_v
  have hy3_notC : y3 ∉ C := by
    intro hy3C
    rcases hy3C with ⟨k, hks, hkv⟩
    have hk0 : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      exact hy3_ne hkv.symm
    set dk := (mgDartStep G)^[k] d.val
    set dprev := mgDartRev G ((mgDartStep G)^[k - 1] d.val)
    have hdk_eq : dk = mgDartTurn G dprev := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk0).symm
      have hstep_eq : mgDartStep G ((mgDartStep G)^[k - 1] d.val) = dk := by
        rw [← Function.iterate_succ_apply' (mgDartStep G) (k - 1) d.val, Nat.succ_eq_add_one, ← hk1]
      exact hstep_eq.symm
    have hdprev_v : dprev.val.1 = dk.val.1 := by rw [hdk_eq, mgDartTurn_vertex]
    have hy3_deg2 : mgDegree G dk.val.1 = 2 := mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 d.val hk0 hks
    have he3_in_y3 : dk.val.1 ∈ G.endpoints e3 := by
      rw [hkv, mg_endpoints_eq_other G he3_v]
      exact Sym2.mem_mk_right v y3
    have he3_cases : e3 = dk.val.2 ∨ e3 = dprev.val.2 := by
      by_cases h1 : e3 = dprev.val.2
      · exact Or.inr h1
      · left
        have hturn := mgDartTurn_eq_of_deg2 G (by rw [hdprev_v]; exact hy3_deg2) h1 (by rw [hdprev_v]; exact he3_in_y3)
        rw [← hdk_eq] at hturn
        exact hturn.symm
    rcases he3_cases with h_eq | h_eq
    · have hv_mem : v ∈ G.endpoints dk.val.2 := by rw [← h_eq]; exact he3_v
      rw [mg_endpoints_eq_other G dk.prop] at hv_mem
      rcases Sym2.mem_iff.mp hv_mem with h1 | h2
      · exact hy3_ne (hkv.symm.trans h1.symm)
      · have hks_eq : k = s := by
          by_contra hne
          have hlt : k < s := lt_of_le_of_ne hks hne
          have h2deg := mgRouteSteps_lt_deg2 G hconn0 hdeg23 hex3 d.val hlt
          change mgDegree G (mgDartRev G dk).val.1 = 2 at h2deg
          have hv3 : mgDegree G v = 3 := d.prop
          rw [h2] at hv3
          change mgDegree G (mgDartRev G dk).val.1 = 3 at hv3
          omega
        have : e3 = d'.val.val.2 := by
          rw [h_eq]
          change ((mgDartStep G)^[k] d.val).val.2 = ((mgDartStep G)^[s] d.val).val.2
          rw [hks_eq]
        exact he3_ne2 this
    · have hv_mem : v ∈ G.endpoints dprev.val.2 := by rw [← h_eq]; exact he3_v
      have hrev_eq : G.endpoints dprev.val.2 = s(((mgDartStep G)^[k - 1] d.val).val.1, dprev.val.1) :=
        mg_endpoints_eq_other G ((mgDartStep G)^[k - 1] d.val).prop
      rw [hrev_eq] at hv_mem
      rcases Sym2.mem_iff.mp hv_mem with h1 | h2
      · have hk1_zero : k - 1 = 0 := by
          by_contra hne
          have hpos : 0 < k - 1 := Nat.pos_of_ne_zero hne
          have h2deg := mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 d.val hpos (by omega)
          rw [← h1] at h2deg
          have hv3 : mgDegree G v = 3 := d.prop
          omega
        have : e3 = d.val.val.2 := by
          rw [h_eq]
          change ((mgDartStep G)^[k - 1] d.val).val.2 = d.val.val.2
          rw [hk1_zero, Function.iterate_zero_apply]
        exact he3_ne1 this
      · exact hy3_ne (hkv.symm.trans (hdprev_v.symm.trans h2.symm))
  have hconn_e3 := hec {e3} (by simp)
  obtain ⟨p⟩ := hconn_e3 v y3
  obtain ⟨x, y, hxC, hyC, hadj⟩ := walk_crosses_set p hvC hy3_notC
  rw [mgRetainedGraph_adj_iff] at hadj
  rcases hadj with ⟨_, e, hee3, heq⟩
  have hne : e ≠ e3 := by simpa using hee3
  have hxe : x ∈ G.endpoints e := by rw [heq]; exact Sym2.mem_mk_left x y
  exact hyC (hC_closed x hxC e hne hxe y heq)

private noncomputable def mgBuildRoute {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : V3Dart G) : MultigraphRoute G :=
  let s := mgRouteSteps G hconn0 hdeg23 hex3 d.val
  { length := s + 1
    positive := Nat.succ_pos s
    vertex := fun i =>
      if _ : i.val ≤ s then ((mgDartStep G)^[i.val] d.val).val.1
      else (mgDartRev G ((mgDartStep G)^[s] d.val)).val.1
    edge := fun i => ((mgDartStep G)^[i.val] d.val).val.2
    follows := fun i => by
      have hi : i.val ≤ s := Nat.le_of_lt_succ i.isLt
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [dite_eq_left_of_eq_true (eq_true hi)]
      by_cases hi' : i.val + 1 ≤ s
      · rw [dite_eq_left_of_eq_true (eq_true hi'), mgDart_iter_vertex_eq]
        exact mg_endpoints_eq_other G ((mgDartStep G)^[i.val] d.val).prop
      · rw [dite_eq_right_of_eq_false (eq_false hi')]
        have his : i.val = s := by omega
        rw [his]
        exact mg_endpoints_eq_other G ((mgDartStep G)^[s] d.val).prop }


private lemma mgBuildRoute_vertex_le {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : V3Dart G) (i : Fin ((mgBuildRoute G hconn0 hdeg23 hex3 d).length + 1))
    (hi : i.val ≤ mgRouteSteps G hconn0 hdeg23 hex3 d.val) :
    (mgBuildRoute G hconn0 hdeg23 hex3 d).vertex i = ((mgDartStep G)^[i.val] d.val).val.1 := by
  change (if _ : i.val ≤ mgRouteSteps G hconn0 hdeg23 hex3 d.val
    then ((mgDartStep G)^[i.val] d.val).val.1
    else (mgDartRev G ((mgDartStep G)^[mgRouteSteps G hconn0 hdeg23 hex3 d.val] d.val)).val.1) = _
  rw [dite_eq_left_of_eq_true (eq_true hi)]

private lemma mgBuildRoute_vertex_gt {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d : V3Dart G) (i : Fin ((mgBuildRoute G hconn0 hdeg23 hex3 d).length + 1))
    (hi : ¬ i.val ≤ mgRouteSteps G hconn0 hdeg23 hex3 d.val) :
    (mgBuildRoute G hconn0 hdeg23 hex3 d).vertex i =
      (mgDartOpp G hconn0 hdeg23 hex3 d).val.val.1 := by
  change (if _ : i.val ≤ mgRouteSteps G hconn0 hdeg23 hex3 d.val
    then ((mgDartStep G)^[i.val] d.val).val.1
    else (mgDartRev G ((mgDartStep G)^[mgRouteSteps G hconn0 hdeg23 hex3 d.val] d.val)).val.1) = _
  rw [dite_eq_right_of_eq_false (eq_false hi)]
  rfl

private lemma mg_every_edge_in_v3_route {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (e : Fin G.edgeCount) :
    ∃ (d : V3Dart G) (k : ℕ), k ≤ mgRouteSteps G hconn0 hdeg23 hex3 d.val ∧
      ((mgDartStep G)^[k] d.val).val.2 = e := by
  rcases sym2_exists_eq (G.endpoints e) with ⟨u, v, heq⟩
  have hu : u ∈ G.endpoints e := by rw [heq]; exact Sym2.mem_mk_left u v
  let d0 : MgDart G := ⟨(u, e), hu⟩
  set t := mgRouteSteps G hconn0 hdeg23 hex3 d0
  let d : V3Dart G := ⟨mgDartRev G ((mgDartStep G)^[t] d0), mgRouteSteps_spec G hconn0 hdeg23 hex3 d0⟩
  have hrev_t : (mgDartStep G)^[t] d.val = mgDartRev G d0 := by
    have h1 := mgDart_rev_step_iter G d0 t t le_rfl
    simpa [d] using h1
  have hle : t ≤ mgRouteSteps G hconn0 hdeg23 hex3 d.val := by
    by_contra hlt
    push Not at hlt
    set r := mgRouteSteps G hconn0 hdeg23 hex3 d.val
    have h3 := mgRouteSteps_spec G hconn0 hdeg23 hex3 d.val
    have h1 := mgDart_rev_step_iter G d0 t r (le_of_lt hlt)
    change mgDegree G (mgDartRev G ((mgDartStep G)^[r] (mgDartRev G ((mgDartStep G)^[t] d0)))).val.1 = 3 at h3
    rw [h1, mgDartRev_rev] at h3
    have h2 := mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 d0 (by omega : 0 < t - r) (Nat.sub_le t r)
    omega
  refine ⟨d, t, hle, ?_⟩
  rw [hrev_t]
  rfl

private lemma mg_same_dart_same_v3 {n : ℕ} (G : CubicMultigraph n)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (d1 d2 : V3Dart G) {k1 k2 : ℕ}
    (hk1 : k1 ≤ mgRouteSteps G hconn0 hdeg23 hex3 d1.val)
    (hk2 : k2 ≤ mgRouteSteps G hconn0 hdeg23 hex3 d2.val)
    (hEq : (mgDartStep G)^[k1] d1.val = (mgDartStep G)^[k2] d2.val) :
    d1 = d2 ∧ k1 = k2 := by
  wlog hle : k1 ≤ k2 generalizing d1 d2 k1 k2
  · obtain ⟨hd, hk⟩ := this d2 d1 hk2 hk1 hEq.symm (le_of_not_ge hle)
    exact ⟨hd.symm, hk.symm⟩
  have h0 : d1.val = (mgDartStep G)^[k2 - k1] d2.val := by
    have hcomp : (mgDartStep G)^[k1] d1.val = (mgDartStep G)^[k1] ((mgDartStep G)^[k2 - k1] d2.val) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle]
      exact hEq
    exact (mgDartStep_inj G).iterate k1 hcomp
  have hk_eq : k1 = k2 := by
    by_contra hne
    have hpos : 0 < k2 - k1 := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)
    have h2 := mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 d2.val hpos (by omega)
    rw [← h0] at h2
    have h3 := d1.prop
    omega
  subst hk_eq
  rw [Nat.sub_self, Function.iterate_zero_apply] at h0
  exact ⟨Subtype.ext h0, rfl⟩

-- Factor out the degree-two reduction construction parameterized by explicit equivalences
-- to avoid whnf unfolding of Fintype.card / Fintype.equivFin.
private lemma mg_deg2_reduction_with_equivs {n m edgeCountH dCard : ℕ}
    (G : CubicMultigraph n) (hn : 3 ≤ n)
    (hloop : mgLoopless G)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hec : mgEdgeConnected G 2)
    (hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3)
    (hex3 : ∃ v, mgDegree G v = 3)
    (eV3 : Fin m ≃ {v : Fin n // mgDegree G v = 3})
    (eD : V3Dart G ≃ Fin dCard)
    (eH : Fin edgeCountH ≃ {d : V3Dart G // eD d < eD (mgDartOpp G hconn0 hdeg23 hex3 d)}) :
    ∃ H : CubicMultigraph m,
      mgLoopless H ∧ mgCubic H ∧ mgEdgeConnected H 2 ∧
        Nonempty (DegreeTwoReduction G ∅ H) := by
  classical
  let Φ : V3Dart G → V3Dart G := mgDartOpp G hconn0 hdeg23 hex3
  have hΦ_inv : ∀ d, Φ (Φ d) = d := mgDartOpp_opp G hconn0 hdeg23 hex3
  have hΦ_ne : ∀ d, Φ d ≠ d := mgDartOpp_ne G hloop hconn0 hdeg23 hex3
  have hΦ_vne : ∀ d, (Φ d).val.val.1 ≠ d.val.val.1 := mgDartOpp_vertex_ne G hloop hconn0 hec hdeg23 hex3
  let H : CubicMultigraph m :=
    { edgeCount := edgeCountH
      endpoints := fun j =>
        let d := (eH j).val
        s(eV3.symm ⟨d.val.val.1, d.prop⟩, eV3.symm ⟨(Φ d).val.val.1, (Φ d).prop⟩) }
  have hH_loop : mgLoopless H := by
    intro j
    show ¬ (s(eV3.symm ⟨(eH j).val.val.val.1, (eH j).val.prop⟩,
              eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩)).IsDiag
    rw [Sym2.mk_isDiag_iff]
    intro h
    have h1 := congrArg (fun x => (eV3 x).val) h
    simp only [Equiv.apply_symm_apply] at h1
    exact hΦ_vne (eH j).val h1.symm
  let retV : Fin m ≃ {v : Fin n // mgRetainedDegree G ∅ v = 3} :=
    eV3.trans (Equiv.subtypeEquivRight (fun v => by rw [mgRetainedDegree_empty]))
  let routeH : Fin H.edgeCount → MultigraphRoute G :=
    fun j => mgBuildRoute G hconn0 hdeg23 hex3 (eH j).val
  have hpart : ∀ e : Fin G.edgeCount, ∃! pos : Σ j : Fin H.edgeCount, Fin (routeH j).length,
      (routeH pos.1).edge pos.2 = e := by
    intro e
    obtain ⟨d, k, hks, hke⟩ := mg_every_edge_in_v3_route G hconn0 hdeg23 hex3 e
    have hor : eD d < eD (Φ d) ∨ eD (Φ d) < eD d := by
      rcases lt_trichotomy (eD d) (eD (Φ d)) with h1 | h2 | h3
      · exact Or.inl h1
      · exact absurd (eD.injective h2).symm (hΦ_ne d)
      · exact Or.inr h3
    have hex_pos : ∃ pos : Σ j : Fin H.edgeCount, Fin (routeH j).length,
        (routeH pos.1).edge pos.2 = e := by
      rcases hor with hlt | hgt
      · let j : Fin H.edgeCount := eH.symm ⟨d, hlt⟩
        have hj : (eH j).val = d := congrArg Subtype.val (eH.apply_symm_apply ⟨d, hlt⟩)
        refine ⟨⟨j, ⟨k, by
          show k < mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val + 1
          rw [hj]; omega⟩⟩, ?_⟩
        show ((mgDartStep G)^[k] (eH j).val.val).val.2 = e
        rw [hj]; exact hke
      · have hlt' : eD (Φ d) < eD (Φ (Φ d)) := by rw [hΦ_inv]; exact hgt
        let j : Fin H.edgeCount := eH.symm ⟨Φ d, hlt'⟩
        have hj : (eH j).val = Φ d := congrArg Subtype.val (eH.apply_symm_apply ⟨Φ d, hlt'⟩)
        set s := mgRouteSteps G hconn0 hdeg23 hex3 d.val
        have hs_opp : mgRouteSteps G hconn0 hdeg23 hex3 (Φ d).val = s :=
          mgRouteSteps_opp G hconn0 hdeg23 hex3 d
        refine ⟨⟨j, ⟨s - k, by
          show s - k < mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val + 1
          rw [hj, hs_opp]; omega⟩⟩, ?_⟩
        show ((mgDartStep G)^[s - k] (eH j).val.val).val.2 = e
        rw [hj]
        have h1 := mgDart_rev_step_iter G d.val s (s - k) (Nat.sub_le s k)
        change ((mgDartStep G)^[s - k] (mgDartRev G ((mgDartStep G)^[s] d.val))).val.2 = e
        rw [h1, Nat.sub_sub_self hks]
        exact hke
    rcases hex_pos with ⟨pos0, hpos0⟩
    refine ⟨pos0, hpos0, ?_⟩
    intro pos hpos
    set d1 := (eH pos.1).val
    set d2 := (eH pos0.1).val
    set k1 := pos.2.val
    set k2 := pos0.2.val
    have hk1 : k1 ≤ mgRouteSteps G hconn0 hdeg23 hex3 d1.val := Nat.le_of_lt_succ pos.2.isLt
    have hk2 : k2 ≤ mgRouteSteps G hconn0 hdeg23 hex3 d2.val := Nat.le_of_lt_succ pos0.2.isLt
    have heq_e : ((mgDartStep G)^[k1] d1.val).val.2 = ((mgDartStep G)^[k2] d2.val).val.2 :=
      hpos.trans hpos0.symm
    rcases mgDart_same_edge_cases G heq_e with hsame | hrev
    · obtain ⟨hd, hk⟩ := mg_same_dart_same_v3 G hconn0 hdeg23 hex3 d1 d2 hk1 hk2 hsame
      have hj : pos.1 = pos0.1 := eH.injective (Subtype.ext hd)
      cases pos; cases pos0
      simp only at hj hk
      subst hj
      congr 1
      exact Fin.ext hk
    · set s2 := mgRouteSteps G hconn0 hdeg23 hex3 d2.val
      have hstep_opp : (mgDartStep G)^[s2 - k2] (Φ d2).val = mgDartRev G ((mgDartStep G)^[k2] d2.val) := by
        have h1 := mgDart_rev_step_iter G d2.val s2 (s2 - k2) (Nat.sub_le s2 k2)
        rw [Nat.sub_sub_self hk2] at h1
        exact h1
      have hs2_opp : mgRouteSteps G hconn0 hdeg23 hex3 (Φ d2).val = s2 :=
        mgRouteSteps_opp G hconn0 hdeg23 hex3 d2
      obtain ⟨hd, _⟩ := mg_same_dart_same_v3 G hconn0 hdeg23 hex3 d1 (Φ d2) hk1
        (by rw [hs2_opp]; exact Nat.sub_le s2 k2) (hrev.trans hstep_opp.symm)
      have hlt1 : eD d1 < eD (Φ d1) := (eH pos.1).prop
      have hlt2 : eD d2 < eD (Φ d2) := (eH pos0.1).prop
      rw [hd, hΦ_inv] at hlt1
      exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
  have hred : DegreeTwoReduction G ∅ H :=
    { retainedVertex := retV
      route := routeH
      endpointsAgree := fun j => by
        show Sym2.map (fun v => (retV v).val)
          s(eV3.symm ⟨(eH j).val.val.val.1, (eH j).val.prop⟩,
            eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩) =
          s((routeH j).vertex 0, (routeH j).vertex (Fin.last (routeH j).length))
        change s((retV (eV3.symm ⟨(eH j).val.val.val.1, (eH j).val.prop⟩)).val,
                 (retV (eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩)).val) =
          s((routeH j).vertex 0, (routeH j).vertex (Fin.last (routeH j).length))
        have hL : (retV (eV3.symm ⟨(eH j).val.val.val.1, (eH j).val.prop⟩)).val =
            (routeH j).vertex 0 := by
          have h1 : (routeH j).vertex 0 = (eH j).val.val.val.1 := by
            simpa using mgBuildRoute_vertex_le G hconn0 hdeg23 hex3 (eH j).val 0 (Nat.zero_le _)
          rw [h1]
          simp [retV]
        have hR : (retV (eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩)).val =
            (routeH j).vertex (Fin.last (routeH j).length) := by
          have h1 : (routeH j).vertex (Fin.last (routeH j).length) = (Φ (eH j).val).val.val.1 :=
            mgBuildRoute_vertex_gt G hconn0 hdeg23 hex3 (eH j).val (Fin.last _) (by simp [mgBuildRoute])
          rw [h1]
          simp [retV]
        rw [hL, hR]
      internalDegree := fun j i hi0 hiL => by
        rw [mgRetainedDegree_empty]
        have hlen : (routeH j).length = mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val + 1 := rfl
        have hi_le : i.val ≤ mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val := by
          have := i.isLt; omega
        have hpos : 0 < i.val := Nat.pos_of_ne_zero hi0
        show mgDegree G (if _ : i.val ≤ mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val
          then ((mgDartStep G)^[i.val] (eH j).val.val).val.1
          else (mgDartRev G ((mgDartStep G)^[mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val] (eH j).val.val)).val.1) = 2
        rw [dite_eq_left_of_eq_true (eq_true hi_le)]
        exact mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 (eH j).val.val hpos hi_le
      usesRetainedEdges := fun _ _ => Finset.notMem_empty _
      partition := fun e _ => hpart e }
  have hH_cubic : mgCubic H := by
    intro v
    unfold mgDegree
    let SG := Finset.univ.filter (fun e : Fin G.edgeCount => (eV3 v).val ∈ G.endpoints e)
    have hSG_card : SG.card = 3 := (eV3 v).prop
    rw [← hSG_card]
    refine Finset.card_bij
      (fun j _ =>
        if (eH j).val.val.val.1 = (eV3 v).val then (eH j).val.val.val.2
        else (Φ (eH j).val).val.val.2)
      (fun j hj => ?_) (fun j1 hj1 j2 hj2 hEq => ?_) (fun e he => ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hv_mem : v ∈ H.endpoints j := (Finset.mem_filter.mp hj).2
      split_ifs with h1
      · rw [← h1]; exact (eH j).val.val.prop
      · rcases Sym2.mem_iff.mp hv_mem with hv1 | hv2
        · exfalso; apply h1
          have := congrArg (fun x => (eV3 x).val) hv1
          simpa using this.symm
        · have := congrArg (fun x => (eV3 x).val) hv2
          simp only [Equiv.apply_symm_apply] at this
          rw [this]; exact (Φ (eH j).val).val.prop
    · have hv1 : v ∈ H.endpoints j1 := (Finset.mem_filter.mp hj1).2
      have hv2 : v ∈ H.endpoints j2 := (Finset.mem_filter.mp hj2).2
      let d1 : V3Dart G := if (eH j1).val.val.val.1 = (eV3 v).val then (eH j1).val else Φ (eH j1).val
      let d2 : V3Dart G := if (eH j2).val.val.val.1 = (eV3 v).val then (eH j2).val else Φ (eH j2).val
      have hd1_v : d1.val.val.1 = (eV3 v).val := by
        dsimp only [d1]
        split_ifs with h1
        · exact h1
        · rcases Sym2.mem_iff.mp hv1 with ha | hb
          · exfalso; apply h1; simpa using (congrArg (fun x => (eV3 x).val) ha).symm
          · simpa using (congrArg (fun x => (eV3 x).val) hb).symm
      have hd2_v : d2.val.val.1 = (eV3 v).val := by
        dsimp only [d2]
        split_ifs with h2
        · exact h2
        · rcases Sym2.mem_iff.mp hv2 with ha | hb
          · exfalso; apply h2; simpa using (congrArg (fun x => (eV3 x).val) ha).symm
          · simpa using (congrArg (fun x => (eV3 x).val) hb).symm
      have hd1_e : d1.val.val.2 = if (eH j1).val.val.val.1 = (eV3 v).val then (eH j1).val.val.val.2 else (Φ (eH j1).val).val.val.2 := by
        dsimp only [d1]; split_ifs <;> rfl
      have hd2_e : d2.val.val.2 = if (eH j2).val.val.val.1 = (eV3 v).val then (eH j2).val.val.val.2 else (Φ (eH j2).val).val.val.2 := by
        dsimp only [d2]; split_ifs <;> rfl
      have hd_eq : d1 = d2 := Subtype.ext (Subtype.ext (Prod.ext (hd1_v.trans hd2_v.symm) (hd1_e.trans (hEq.trans hd2_e.symm))))
      have hcan : ∀ (j : Fin H.edgeCount) (d : V3Dart G),
          (d = (eH j).val ∨ d = Φ (eH j).val) →
          (eH j).val = if eD d < eD (Φ d) then d else Φ d := by
        intro j d hor
        rcases hor with rfl | rfl
        · rw [ite_eq_left (eH j).prop]
        · have hlt : eD (eH j).val < eD (Φ (eH j).val) := (eH j).prop
          rw [ite_eq_right (by rw [hΦ_inv]; exact not_lt.mpr (le_of_lt hlt)), hΦ_inv]
      have hor1 : d1 = (eH j1).val ∨ d1 = Φ (eH j1).val := by dsimp only [d1]; split_ifs <;> simp
      have hor2 : d2 = (eH j2).val ∨ d2 = Φ (eH j2).val := by dsimp only [d2]; split_ifs <;> simp
      have heH_eq : (eH j1).val = (eH j2).val := by
        rw [hcan j1 d1 hor1, hcan j2 d2 hor2, hd_eq]
      exact eH.injective (Subtype.ext heH_eq)
    · have hev : (eV3 v).val ∈ G.endpoints e := (Finset.mem_filter.mp he).2
      let d : V3Dart G := ⟨⟨((eV3 v).val, e), hev⟩, (eV3 v).prop⟩
      rcases lt_trichotomy (eD d) (eD (Φ d)) with hlt | heq | hgt
      · let j : Fin H.edgeCount := eH.symm ⟨d, hlt⟩
        have hj_val : (eH j).val = d := congrArg Subtype.val (eH.apply_symm_apply ⟨d, hlt⟩)
        refine ⟨j, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ j, ?_⟩
          show v ∈ s(eV3.symm ⟨(eH j).val.val.val.1, (eH j).val.prop⟩,
                     eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩)
          have : eV3.symm ⟨(eH j).val.val.val.1, (eH j).val.prop⟩ = v := by
            apply eV3.injective
            rw [eV3.apply_symm_apply]
            exact Subtype.ext (by rw [hj_val])
          rw [this]; exact Sym2.mem_mk_left _ _
        · rw [ite_eq_left (by rw [hj_val])]
          rw [hj_val]
      · exact absurd (eD.injective heq).symm (hΦ_ne d)
      · have hlt' : eD (Φ d) < eD (Φ (Φ d)) := by rw [hΦ_inv]; exact hgt
        let j : Fin H.edgeCount := eH.symm ⟨Φ d, hlt'⟩
        have hj_val : (eH j).val = Φ d := congrArg Subtype.val (eH.apply_symm_apply ⟨Φ d, hlt'⟩)
        refine ⟨j, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ j, ?_⟩
          show v ∈ s(eV3.symm ⟨(eH j).val.val.val.1, (eH j).val.prop⟩,
                     eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩)
          have : eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩ = v := by
            apply eV3.injective
            rw [eV3.apply_symm_apply]
            exact Subtype.ext (by rw [hj_val, hΦ_inv])
          rw [this]; exact Sym2.mem_mk_right _ _
        · rw [ite_eq_right (by rw [hj_val]; exact hΦ_vne d)]
          rw [hj_val, hΦ_inv]
  have hH_ec : mgEdgeConnected H 2 := by
    intro deleted hcard
    have : Nonempty (Fin m) := ⟨eV3.symm ⟨hex3.choose, hex3.choose_spec⟩⟩
    let deletedG : Finset (Fin G.edgeCount) :=
      deleted.image (fun j => (routeH j).edge ⟨0, (routeH j).positive⟩)
    have hdelG_card : deletedG.card < 2 :=
      lt_of_le_of_lt Finset.card_image_le hcard
    have hG1_conn := hec deletedG hdelG_card
    have hex_inc : ∀ x : Fin n, ∃ e : Fin G.edgeCount, x ∈ G.endpoints e := by
      intro x
      have hge : 2 ≤ (Finset.univ.filter (fun e => x ∈ G.endpoints e)).card := mg_deg_ge_two G hn hec x
      have hpos : 0 < (Finset.univ.filter (fun e => x ∈ G.endpoints e)).card := by omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      exact ⟨e, (Finset.mem_filter.mp he).2⟩
    let anchor : Fin n → Fin m := fun x =>
      if hx : mgDegree G x = 3 then eV3.symm ⟨x, hx⟩
      else
        let e := (hex_inc x).choose
        let j := (hpart e).choose.1
        eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩
    have hanchor_deg2 : ∀ (x : Fin n) (hx : mgDegree G x ≠ 3) (j : Fin H.edgeCount)
        (k : Fin (routeH j).length), x ∈ G.endpoints ((routeH j).edge k) →
        anchor x = eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩ := by
      intro x hx j k hxmem
      dsimp only [anchor]
      rw [dite_eq_right_of_eq_false (eq_false hx)]
      set e0 := (hex_inc x).choose
      have he0_mem : x ∈ G.endpoints e0 := (hex_inc x).choose_spec
      set pos0 := (hpart e0).choose
      have hj_eq : pos0.1 = j := by
        have hfollows := (routeH j).follows k
        rw [hfollows] at hxmem
        have hk_le_s : k.val ≤ mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val := Nat.le_of_lt_succ k.isLt
        have hcast : (routeH j).vertex k.castSucc = ((mgDartStep G)^[k.val] (eH j).val.val).val.1 :=
          mgBuildRoute_vertex_le G hconn0 hdeg23 hex3 (eH j).val k.castSucc hk_le_s
        have hex_i : ∃ i : ℕ, 0 < i ∧ i ≤ mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val ∧
            ((mgDartStep G)^[i] (eH j).val.val).val.1 = x := by
          rcases Sym2.mem_iff.mp hxmem with hL | hR
          · by_cases hk0 : k.val = 0
            · exfalso
              have hx3 : mgDegree G x = 3 := by
                rw [hL, hcast, hk0, Function.iterate_zero_apply]
                exact (eH j).val.prop
              exact hx hx3
            · exact ⟨k.val, Nat.pos_of_ne_zero hk0, hk_le_s, hcast.symm.trans hL.symm⟩
          · by_cases hks : k.val = mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val
            · exfalso
              have hsucc : (routeH j).vertex k.succ = (Φ (eH j).val).val.val.1 :=
                mgBuildRoute_vertex_gt G hconn0 hdeg23 hex3 (eH j).val k.succ (by simp [hks])
              have hx3 : mgDegree G x = 3 := by
                rw [hR, hsucc]
                exact (Φ (eH j).val).prop
              exact hx hx3
            · have hk1_le : k.val + 1 ≤ mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val := by omega
              have hsucc : (routeH j).vertex k.succ = ((mgDartStep G)^[k.val + 1] (eH j).val.val).val.1 :=
                mgBuildRoute_vertex_le G hconn0 hdeg23 hex3 (eH j).val k.succ hk1_le
              exact ⟨k.val + 1, Nat.succ_pos _, hk1_le, hsucc.symm.trans hR.symm⟩
        rcases hex_i with ⟨i, hi0, his, hix⟩
        set d := (eH j).val.val
        set di := (mgDartStep G)^[i] d
        set dprev := mgDartRev G ((mgDartStep G)^[i - 1] d)
        have hdi_eq : di = mgDartTurn G dprev := by
          have hi1 : i = (i - 1) + 1 := (Nat.sub_add_cancel hi0).symm
          have hstep_eq : mgDartStep G ((mgDartStep G)^[i - 1] d) = di := by
            rw [← Function.iterate_succ_apply' (mgDartStep G) (i - 1) d, Nat.succ_eq_add_one, ← hi1]
          exact hstep_eq.symm
        have hdprev_v : dprev.val.1 = di.val.1 := by rw [hdi_eq, mgDartTurn_vertex]
        have hx_deg2 : mgDegree G di.val.1 = 2 := mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 d hi0 his
        have he0_cases : e0 = di.val.2 ∨ e0 = dprev.val.2 := by
          by_cases h1 : e0 = dprev.val.2
          · exact Or.inr h1
          · left
            have hturn := mgDartTurn_eq_of_deg2 G (by rw [hdprev_v]; exact hx_deg2) h1 (by rw [hdprev_v, hix]; exact he0_mem)
            rw [← hdi_eq] at hturn
            exact hturn.symm
        rcases he0_cases with h_eq | h_eq
        · have hposj : (routeH j).edge ⟨i, by show i < mgRouteSteps G hconn0 hdeg23 hex3 d + 1; omega⟩ = e0 :=
            h_eq.symm
          have huniq := (hpart e0).choose_spec.2 ⟨j, ⟨i, by show i < mgRouteSteps G hconn0 hdeg23 hex3 d + 1; omega⟩⟩ hposj
          exact congrArg Sigma.fst huniq.symm
        · have hposj : (routeH j).edge ⟨i - 1, by show i - 1 < mgRouteSteps G hconn0 hdeg23 hex3 d + 1; omega⟩ = e0 :=
            h_eq.symm
          have huniq := (hpart e0).choose_spec.2 ⟨j, ⟨i - 1, by show i - 1 < mgRouteSteps G hconn0 hdeg23 hex3 d + 1; omega⟩⟩ hposj
          exact congrArg Sigma.fst huniq.symm
      change eV3.symm ⟨(Φ (eH pos0.1).val).val.val.1, (Φ (eH pos0.1).val).prop⟩ =
        eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩
      rw [hj_eq]
    have hanchor_on_route : ∀ (x : Fin n) (j : Fin H.edgeCount) (k : Fin (routeH j).length),
        x ∈ G.endpoints ((routeH j).edge k) →
        anchor x = eV3.symm ⟨(eH j).val.val.val.1, (eH j).val.prop⟩ ∨
        anchor x = eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩ := by
      intro x j k hxmem
      by_cases hx3 : mgDegree G x = 3
      · have hfollows := (routeH j).follows k
        rw [hfollows] at hxmem
        have hk_le_s : k.val ≤ mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val := Nat.le_of_lt_succ k.isLt
        have hcast : (routeH j).vertex k.castSucc = ((mgDartStep G)^[k.val] (eH j).val.val).val.1 :=
          mgBuildRoute_vertex_le G hconn0 hdeg23 hex3 (eH j).val k.castSucc hk_le_s
        rcases Sym2.mem_iff.mp hxmem with hL | hR
        · by_cases hk0 : k.val = 0
          · left; dsimp only [anchor]; rw [dite_eq_left_of_eq_true (eq_true hx3)]
            apply eV3.injective; simp only [Equiv.apply_symm_apply]; apply Subtype.ext
            exact hL.trans (hcast.trans (by rw [hk0]; rfl))
          · exfalso
            have h2 := mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 (eH j).val.val
              (Nat.pos_of_ne_zero hk0) hk_le_s
            have hv_eq : x = ((mgDartStep G)^[k.val] (eH j).val.val).val.1 := hL.trans hcast
            rw [← hv_eq] at h2; omega
        · by_cases hks : k.val = mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val
          · right; dsimp only [anchor]; rw [dite_eq_left_of_eq_true (eq_true hx3)]
            apply eV3.injective; simp only [Equiv.apply_symm_apply]; apply Subtype.ext
            have hsucc : (routeH j).vertex k.succ = (Φ (eH j).val).val.val.1 :=
              mgBuildRoute_vertex_gt G hconn0 hdeg23 hex3 (eH j).val k.succ (by simp [hks])
            exact hR.trans hsucc
          · exfalso
            have hk1_le : k.val + 1 ≤ mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val := by omega
            have h2 := mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 (eH j).val.val (Nat.succ_pos _) hk1_le
            have hsucc : (routeH j).vertex k.succ = ((mgDartStep G)^[k.val + 1] (eH j).val.val).val.1 :=
              mgBuildRoute_vertex_le G hconn0 hdeg23 hex3 (eH j).val k.succ hk1_le
            have hv_eq : x = ((mgDartStep G)^[k.val + 1] (eH j).val.val).val.1 := hR.trans hsucc
            rw [← hv_eq] at h2; omega
      · exact Or.inr (hanchor_deg2 x hx3 j k hxmem)
    have hanchor_pos_route : ∀ (x : Fin n) (j : Fin H.edgeCount) (k : Fin (routeH j).length),
        k.val ≠ 0 → x ∈ G.endpoints ((routeH j).edge k) →
        anchor x = eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩ := by
      intro x j k hk0 hxmem
      by_cases hx3 : mgDegree G x = 3
      · have hfollows := (routeH j).follows k
        rw [hfollows] at hxmem
        have hk_le_s : k.val ≤ mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val := Nat.le_of_lt_succ k.isLt
        have hcast : (routeH j).vertex k.castSucc = ((mgDartStep G)^[k.val] (eH j).val.val).val.1 :=
          mgBuildRoute_vertex_le G hconn0 hdeg23 hex3 (eH j).val k.castSucc hk_le_s
        rcases Sym2.mem_iff.mp hxmem with hL | hR
        · exfalso
          have h2 := mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 (eH j).val.val
            (Nat.pos_of_ne_zero hk0) hk_le_s
          have hv_eq : x = ((mgDartStep G)^[k.val] (eH j).val.val).val.1 := hL.trans hcast
          rw [← hv_eq] at h2; omega
        · by_cases hks : k.val = mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val
          · dsimp only [anchor]; rw [dite_eq_left_of_eq_true (eq_true hx3)]
            apply eV3.injective; simp only [Equiv.apply_symm_apply]; apply Subtype.ext
            have hsucc : (routeH j).vertex k.succ = (Φ (eH j).val).val.val.1 :=
              mgBuildRoute_vertex_gt G hconn0 hdeg23 hex3 (eH j).val k.succ (by simp [hks])
            exact hR.trans hsucc
          · exfalso
            have hk1_le : k.val + 1 ≤ mgRouteSteps G hconn0 hdeg23 hex3 (eH j).val.val := by omega
            have h2 := mgDart_iter_deg2_of_pos_le G hconn0 hdeg23 hex3 (eH j).val.val (Nat.succ_pos _) hk1_le
            have hsucc : (routeH j).vertex k.succ = ((mgDartStep G)^[k.val + 1] (eH j).val.val).val.1 :=
              mgBuildRoute_vertex_le G hconn0 hdeg23 hex3 (eH j).val k.succ hk1_le
            have hv_eq : x = ((mgDartStep G)^[k.val + 1] (eH j).val.val).val.1 := hR.trans hsucc
            rw [← hv_eq] at h2; omega
      · exact hanchor_deg2 x hx3 j k hxmem
    have hstep_lift : ∀ x y : Fin n, (mgRetainedGraph G deletedG).Adj x y →
        (mgRetainedGraph H deleted).Reachable (anchor x) (anchor y) := by
      intro x y hadj
      rw [mgRetainedGraph_adj_iff] at hadj
      rcases hadj with ⟨_, e, he_not_del, heq⟩
      obtain ⟨⟨j, k⟩, hjk, _⟩ := hpart e
      set uH := eV3.symm ⟨(eH j).val.val.val.1, (eH j).val.prop⟩
      set vH := eV3.symm ⟨(Φ (eH j).val).val.val.1, (Φ (eH j).val).prop⟩
      have hxmem : x ∈ G.endpoints ((routeH j).edge k) := by rw [hjk, heq]; exact Sym2.mem_mk_left x y
      have hymem : y ∈ G.endpoints ((routeH j).edge k) := by rw [hjk, heq]; exact Sym2.mem_mk_right x y
      by_cases hj_del : j ∈ deleted
      · have hk0 : k.val ≠ 0 := by
          intro h0
          apply he_not_del
          refine Finset.mem_image.mpr ⟨j, hj_del, ?_⟩
          have hk_eq : (⟨0, (routeH j).positive⟩ : Fin (routeH j).length) = k := Fin.ext h0.symm
          rw [hk_eq]; exact hjk
        rw [hanchor_pos_route x j k hk0 hxmem, hanchor_pos_route y j k hk0 hymem]
      · have hadj_uv : (mgRetainedGraph H deleted).Adj uH vH := by
          rw [mgRetainedGraph_adj_iff]
          refine ⟨?_, j, hj_del, rfl⟩
          intro hEq
          have h1 := congrArg (fun x => (eV3 x).val) hEq
          dsimp only [uH, vH] at h1
          simp only [Equiv.apply_symm_apply] at h1
          exact hΦ_vne (eH j).val h1.symm
        rcases hanchor_on_route x j k hxmem with hx | hx <;>
          rcases hanchor_on_route y j k hymem with hy | hy
        · rw [hx, hy]
        · rw [hx, hy]; exact hadj_uv.reachable
        · rw [hx, hy]; exact hadj_uv.reachable.symm
        · rw [hx, hy]
    refine ⟨fun a b => ?_⟩
    obtain ⟨p⟩ := hG1_conn (eV3 a).val (eV3 b).val
    have hlift : ∀ {u w : Fin n}, (mgRetainedGraph G deletedG).Walk u w →
        (mgRetainedGraph H deleted).Reachable (anchor u) (anchor w) := by
      intro u w q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj _ ih => exact (hstep_lift x y hadj).trans ih
    have hreach := hlift p
    have ha : anchor (eV3 a).val = a := by
      dsimp only [anchor]; rw [dite_eq_left_of_eq_true (eq_true (eV3 a).prop)]; exact eV3.symm_apply_apply a
    have hb : anchor (eV3 b).val = b := by
      dsimp only [anchor]; rw [dite_eq_left_of_eq_true (eq_true (eV3 b).prop)]; exact eV3.symm_apply_apply b
    rwa [ha, hb] at hreach
  exact ⟨H, hH_loop, hH_cubic, hH_ec, ⟨hred⟩⟩

private lemma mg_deg2_reduction {n : ℕ} (G : CubicMultigraph n) (hn : 3 ≤ n)
    (hloop : mgLoopless G) (hdeg : ∀ v, mgDegree G v ≤ 3)
    (hconn0 : (mgRetainedGraph G ∅).Connected)
    (hec : mgEdgeConnected G 2) (hnot2 : ∃ v, mgDegree G v ≠ 2) :
    ∃ m : ℕ, ∃ H : CubicMultigraph m,
      mgLoopless H ∧ mgCubic H ∧ mgEdgeConnected H 2 ∧
        Nonempty (DegreeTwoReduction G ∅ H) := by
  classical
  have hdeg23 : ∀ v, mgDegree G v = 2 ∨ mgDegree G v = 3 := by
    intro v
    have hge := mg_deg_ge_two G hn hec v
    have hle := hdeg v
    omega
  have hex3 : ∃ v, mgDegree G v = 3 := by
    rcases hnot2 with ⟨v, hv⟩
    rcases hdeg23 v with h2 | h3
    · exact absurd h2 hv
    · exact ⟨v, h3⟩
  let V3 := {v : Fin n // mgDegree G v = 3}
  let eV3 : Fin (Fintype.card V3) ≃ V3 := (Fintype.equivFin V3).symm
  let eD : V3Dart G ≃ Fin (Fintype.card (V3Dart G)) := Fintype.equivFin (V3Dart G)
  let Canon := {d : V3Dart G // eD d < eD (mgDartOpp G hconn0 hdeg23 hex3 d)}
  let eH : Fin (Fintype.card Canon) ≃ Canon := (Fintype.equivFin Canon).symm
  exact ⟨Fintype.card V3, mg_deg2_reduction_with_equivs G hn hloop hconn0 hec hdeg23 hex3 eV3 eD eH⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n G hn hloop hdeg hconn0
  refine ⟨⟨mg_kconn_to_edgeConn G hn hloop hconn0,
           mg_edgeConn_to_kconn G hn hdeg hconn0⟩,
          fun hec hnot2 => mg_deg2_reduction G hn hloop hdeg hconn0 hec hnot2⟩

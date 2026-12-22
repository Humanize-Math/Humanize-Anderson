import Critical.AlarmLocalRatio

/-! A weakly detected source can only be supported near a bounded
number of cells, without choosing limits of their centres. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Filter Metric
open scoped ENNReal NNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 960000


open Classical

private theorem cover_by_filter {ι : Type} {l : Filter ι} [NeBot l] {X : Type} [MetricSpace X] [Zero X] {r : ℝ} (N : ℕ)
    (S : ι → Finset X) (A : Set X) (hN : ∀ᶠ n in l, (S n).card ≤ N)
    (h : ∀ x ∈ A, ∀ᶠ n in l, ∃ y ∈ S n, dist x y ≤ r) :
    ∃ c : Fin N → X, ∀ x ∈ A, ∃ i, dist x (c i) ≤ 2*r := by
  induction N generalizing S A with
  | zero =>
    refine ⟨Fin.elim0,fun x hx => ?_⟩
    obtain ⟨n,hn,y,hy,_⟩ := (hN.and (h x hx)).exists
    exact False.elim ((not_lt_of_ge hn) (Finset.card_pos.mpr ⟨y,hy⟩))
  | succ N ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨a,ha⟩ := hA
      let F n := (S n).filter (fun y => r < dist a y)
      have hd : ∀ᶠ n in l, (F n).card ≤ N := by
        filter_upwards [hN,h a ha] with n hn hn'
        obtain ⟨y,hy,hd⟩ := hn'
        have hh : F n ⊂ S n := by
          refine ⟨Finset.filter_subset _ _,fun h' => ?_⟩
          exact (not_lt_of_ge hd) (Finset.mem_filter.mp (h' hy)).2
        exact Nat.le_of_lt_succ ((Finset.card_lt_card hh).trans_le hn)
      let B := {x | x ∈ A ∧ 2*r < dist x a}
      have hb : ∀ x ∈ B, ∀ᶠ n in l, ∃ y ∈ F n, dist x y ≤ r := by
        intro x hx
        filter_upwards [h x hx.1] with n hn
        obtain ⟨y,hy,hd⟩ := hn
        refine ⟨y,Finset.mem_filter.mpr ⟨hy,?_⟩,hd⟩
        linarith only [hx.2,hd,dist_triangle x y a,dist_comm a y]
      obtain ⟨c,hc⟩ := ih F B hd hb
      refine ⟨Fin.cases a c,fun x hx => ?_⟩
      rcases le_or_gt (dist x a) (2*r) with hh|hh
      · exact ⟨0,by simpa only [Fin.cases_zero] using hh⟩
      · obtain ⟨i,hi⟩ := hc x ⟨hx,hh⟩
        exact ⟨i.succ,by simpa only [Fin.cases_succ] using hi⟩
    · exact ⟨fun _ => 0,fun x hx => (hA ⟨x,hx⟩).elim⟩


theorem Lens.spots {r : ℝ} (hr : 0 < r) (z : EuclideanRealL2) :
    ∀ᵐ x ∂volume, z x ≠ 0 → ∃ b : Lens, b.act z ≠ 0 ∧
      ∀ y, b.cut y ≠ 0 → dist x y ≤ r := by
  let e := TopologicalSpace.denseSeq (Coordinates 4)
  have hp : 0 < 2/r := by positivity
  let b (i : ℕ) := cone (isCompact_singleton (x:=e i)) (Set.singleton_nonempty _) hp
  have he (i : ℕ) (x : Coordinates 4) :
      (b i).cut x = max (1-2/r*dist x (e i)) 0 := by
    obtain ⟨y,hy,hd⟩ := (isCompact_singleton (x:=e i)).exists_infDist_eq_dist
      (Set.singleton_nonempty _) x
    have := Set.mem_singleton_iff.mp hy
    simp only [b,cone,hd,this]
  filter_upwards [ae_all_iff.mpr (fun i => (b i).action z),
    Lp.coeFn_zero ℝ 2 (volume : Measure (Coordinates 4))] with x hx h₀ hz
  obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq (Coordinates 4)).exists_dist_lt
    x (show 0 < r/2 by positivity)
  have h₁ : dist x (e i) < r/2 := hi
  refine ⟨b i,fun hu => ?_,fun y hy => ?_⟩
  · have hs : 0 < (b i).cut x := by
      rw [he]
      refine lt_of_lt_of_le (sub_pos.mpr ?_) (le_max_left _ _)
      rw [div_mul_eq_mul_div,div_lt_iff₀ hr]
      linarith
    have hh := hx i
    rw [hu,h₀] at hh
    exact mul_ne_zero hs.ne' hz hh.symm
  · have hs : dist y (e i) < r/2 := by
      by_contra! hge
      apply hy
      rw [he,max_eq_right]
      rw [sub_nonpos,div_mul_eq_mul_div,le_div_iff₀ hr]
      linarith
    linarith only [h₁,hs,dist_triangle x (e i) y,dist_comm (e i) y]

theorem cover_source {ι : Type} {l : Filter ι} [NeBot l] {r : ℝ} (hr : 0 < r)
    (N : ℕ) (S : ι → Finset (Coordinates 4)) (z : EuclideanRealL2)
    (hN : ∀ᶠ n in l, (S n).card ≤ N)
    (h : ∀ b : Lens, b.act z ≠ 0 → ∀ᶠ n in l,
      ∃ x, b.cut x ≠ 0 ∧ ∃ y ∈ S n, dist x y ≤ r) :
    ∃ c : Fin N → Coordinates 4, ∀ᵐ x ∂volume, z x ≠ 0 →
      ∃ i, dist x (c i) ≤ 4*r := by
  let A := {x : Coordinates 4 | ∃ b : Lens, b.act z ≠ 0 ∧
      ∀ y, b.cut y ≠ 0 → dist x y ≤ r}
  have hh (x : Coordinates 4) (hx : x ∈ A) :
      ∀ᶠ n in l, ∃ y ∈ S n, dist x y ≤ 2*r := by
    obtain ⟨b,he,hs⟩ := hx
    filter_upwards [h b he] with n hn
    obtain ⟨v,hv,y,hy,hd⟩ := hn
    exact ⟨y,hy,by linarith only [hs v hv,hd,dist_triangle x v y]⟩
  obtain ⟨c,hc⟩ := cover_by_filter N S A hN hh
  refine ⟨c,?_⟩
  filter_upwards [Lens.spots hr z] with x hx hz
  obtain ⟨i,hi⟩ := hc x (hx hz)
  exact ⟨i,by linarith only [hi]⟩

end Critical.Shield.Alarm

import Critical.AlarmPlate

/-! A bounded count of physically active cells near the observation
forces the same global count of enlarged balls for the limiting
amplitudes. Centres may escape or coalesce along the sequence. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

open Classical

private theorem finite_cover {X : Type} [MetricSpace X] [Zero X] {r : ℝ} (N : ℕ)
    (S : ℕ → Finset X) (A : Set X) (hN : ∀ᶠ n in atTop, (S n).card ≤ N)
    (h : ∀ x ∈ A, ∀ᶠ n in atTop, ∃ y ∈ S n, dist x y ≤ r) :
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
      have hd : ∀ᶠ n in atTop, (F n).card ≤ N := by
        filter_upwards [hN,h a ha] with n hn hn'
        obtain ⟨y,hy,hd⟩ := hn'
        have hh : F n ⊂ S n := by
          refine ⟨Finset.filter_subset _ _,fun h' => ?_⟩
          exact (not_lt_of_ge hd) (Finset.mem_filter.mp (h' hy)).2
        exact Nat.le_of_lt_succ ((Finset.card_lt_card hh).trans_le hn)
      let B := {x | x ∈ A ∧ 2*r < dist x a}
      have hb : ∀ x ∈ B, ∀ᶠ n in atTop, ∃ y ∈ F n, dist x y ≤ r := by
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

namespace Visit
variable (b : Visit (law P : Measure (Space Ω)) scope) (hv : Regular b.p)

def locations (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hv : Regular b.p) (ω : Space Ω) (i : ℕ) :=
  (b.lit W hv 1 (b.prev i) ω).image (fun u =>
    rareCandidateLift b.radius ((b.p.r.tiles (b.prev i)).center u - b.site.z))

theorem plate_near {i : ℕ} {x : Coordinates 4} {ω : Space Ω}
    (h : b.plate W hv ω i x ≠ 0)
    (h₁ : ‖x‖ / (shrink q*shrink q^i) + 1 < b.p.i.length)
    (h₂ : b.radius*(‖x‖+shrink q^i) < 1/2) :
    ∃ y ∈ b.locations W hv ω i, dist x y ≤ shrink q^i := by
  obtain ⟨hi,he⟩ := b.plate_active hv h
  let c := b.p.r.tiles (b.prev i)
  let u := c.label (b.chart x)
  have hc : dist (b.chart x) (c.center u) ≤ b.cellRadius i := c.near _
  obtain ⟨hlo,hup⟩ := b.cellRadii hi
  refine ⟨_,Finset.mem_image.mpr ⟨u,?_,rfl⟩,
    (rareRoughCellProjection_dist_le_iff b.radius_pos b.site.z (c.center u) x h₂).mp
      (hc.trans hup)⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he⟩
  rw [Metric.mem_ball,pow_one]
  change dist b.site.z (c.center u) < b.p.i.length*b.cellRadius i
  have ha := shrink_pos q
  have hp := b.radius_pos
  have hh : b.radius*‖x‖ ≤ (‖x‖ / (shrink q*shrink q^i))*b.cellRadius i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by positivity))
    exact le_of_eq (by field_simp; ring)
  have hx := mul_lt_mul_of_pos_right h₁ (b.cellRadius_pos i)
  linarith only [dist_triangle b.site.z (b.chart x) (c.center u),b.chart_dist x,hc,hh,hx]

end Visit

structure Sparse (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (z : ℕ → Space Ω) : Prop where
  regular : ∀ n, Regular (v n).p
  large : Tendsto (length v) atTop atTop
  small : Tendsto (fun n => (v n).radius) atTop (𝓝 0)
  bounded : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ j < (v n).j,
    (((v n).lit W (regular n) 1 j (z n)).card:ℝ) ≤ K

theorem Focus.sparse {hr : ∀ n, (v n).p.Origin W φ L B} {ρ : ℕ → ℕ}
    (b : Focus hr ρ z) (hl : Tendsto (length v) atTop atTop) (hρ : StrictMono ρ) :
    Sparse W (v ∘ ρ) z := by
  have ht := hl.comp hρ.tendsto_atTop
  obtain ⟨K,_,hk⟩ := b.bounded
  refine ⟨fun n => (hr (ρ n)).regular,ht,?_,K,hk 1⟩
  have h := Visit.period (b := v ∘ ρ) ht (fun n => (hr (ρ n)).high)
  simpa only [one_div,← Pi.inv_def,inv_inv] using h.inv_tendsto_atTop

namespace Sparse
variable (b : Sparse W v z)

theorem cover : ∃ N : ℕ, ∀ (i : ℕ) (g : Coordinates 4 → ℝ),
    (∀ x, Tendsto (fun n => (v n).plate W (b.regular n) (z n) i x) atTop (𝓝 (g x))) →
    ∃ c : Fin N → Coordinates 4, ∀ x, g x ≠ 0 → ∃ j, dist x (c j) ≤ 2*shrink q^i := by
  obtain ⟨K,hK⟩ := b.bounded
  refine ⟨⌈K⌉₊,fun i g hh => ?_⟩
  let F n := (v n).locations W (b.regular n) (z n) i
  let S n := if i < (v n).j then F n else ∅
  refine finite_cover ⌈K⌉₊ S {x | g x ≠ 0} ?_ ?_
  · filter_upwards [hK] with n hn
    dsimp only [S]
    split
    · rename_i hi
      apply Finset.card_image_le.trans
      exact_mod_cast (hn _ ((v n).prev_lt hi)).trans (Nat.le_ceil K)
    · simp
  · intro x hx
    have hu := b.small.mul_const (‖x‖+shrink q^i)
    rw [zero_mul] at hu
    filter_upwards [(hh x).eventually (eventually_ne_nhds (show g x ≠ 0 from hx)),
      b.large.eventually (eventually_gt_atTop (‖x‖/(shrink q*shrink q^i)+1)),
      hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hm ht
    dsimp only [S]
    rw [if_pos ((v n).plate_active (b.regular n) hn).1]
    exact (v n).plate_near (b.regular n) hn hm ht

end Sparse
end Critical.Shield.Alarm


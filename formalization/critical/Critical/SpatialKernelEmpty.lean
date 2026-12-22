import Critical.SpatialKernelChallenge

/-! No surviving mask at a fixed relative level. The growing
neighbourhood contains a polynomial number of mesh cells. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 150000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B)}
  {α ρ : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}

def alert (u : Visit (law P : Measure (Space Ω)) scope) (i : ℕ) :=
  ⋃ k ∈ u.nearby 1 (u.prev i), (u.p.site (u.prev i) k).relaxed

def Silent (v : ℕ → Visit (law P : Measure (Space Ω)) scope)
    (z : ℕ → Space Ω) : Prop :=
  ∀ i, ∀ᶠ n in atTop, z n ∉ alert (v n) i

theorem Silent.sub {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {z : ℕ → Space Ω} (h : Silent v z) {t : ℕ → ℕ} (ht : StrictMono t) :
    Silent (v ∘ t) (z ∘ t) := fun i => ht.tendsto_atTop.eventually (h i)

theorem alert_price (u : Visit (law P : Measure (Space Ω)) scope)
    (hr : Regular u.p) (hi : i < u.j) (h : QuietMasks Wn φ u.p u.j κ)
    (hx : Reads Wn φ u.p x (aperture κ*u.cellRadius i) E) :
    (supply P).real (E ∩ alert u i) ≤
      3^4*u.p.i.length^4*(Real.exp (-κ*u.p.i.length)*(supply P).real E +
        Real.exp (-64*u.p.i.length)) := by
  have hh := u.prev_lt hi
  rw [inter_comm,alert]
  have hu : (⋃ k ∈ u.nearby 1 (u.prev i), (u.p.site (u.prev i) k).relaxed) ∩ E ⊆
      ⋃ k ∈ u.nearby 1 (u.prev i), ((u.p.site (u.prev i) k).relaxed ∩ E) := by
    intro z hz
    obtain ⟨k,hk,hz'⟩ := Set.mem_iUnion₂.mp hz.1
    exact Set.mem_iUnion₂.mpr ⟨k,hk,hz',hz.2⟩
  refine (measureReal_mono hu).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun k _ => h _ hh k x E hx)).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (u.nearby_size hr 1 _ hh) (by positivity)

theorem alert_budget (hk : 0 < κ) :
    ∀ᶠ M : ℝ in atTop, ∀ Y : ℝ, Real.exp (-48*M) ≤ Y →
      3^4*M^4*(Real.exp (-κ*M)*Y + Real.exp (-64*M)) ≤ Real.exp (-(min κ 16/2)*M)*Y := by
  let c := min κ 16
  have hc : 0 < c := lt_min hk (by norm_num)
  filter_upwards [Reset.eventually_poly (half_pos hc) 4 (2*3^4),eventually_ge_atTop (0:ℝ)]
    with M h hn
  intro Y hY
  have hy := (Real.exp_pos _).le.trans hY
  have hs : Real.exp (-64*M) ≤ Real.exp (-c*M)*Y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hY (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right (show c ≤ 16 from min_le_right _ _) hn])
  have ht := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (show c ≤ κ from min_le_left _ _)) hn)) hy
  refine (mul_le_mul_of_nonneg_left (add_le_add ht hs)
    (by positivity : 0 ≤ 3^4*M^4)).trans ?_
  rw [show 3^4*M^4*(Real.exp (-c*M)*Y + Real.exp (-c*M)*Y) =
    (2*3^4*M^4)*Real.exp (-c*M)*Y by ring]
  refine mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_) hy
  rw [← Real.exp_add]
  unfold c
  congr 1
  ring

theorem RunPeaks.silent (p : RunPeaks Wn φ m L B J rates D d v U ρ α)
    (hk : 0 < κ) (hq : ∀ᶠ n in atTop, QuietMasks Wn φ (v n).p (v n).j κ) (i : ℕ) :
    OffBall.Small (supply P) U (falsePeaks v ρ D d) (fun n => alert (v n) i) := by
  have ha := shrink_pos q
  have hb := aperture_pos hk
  refine p.occupied.relative (half_pos (lt_min hk (by norm_num : (0:ℝ) < 16))) ?_
  filter_upwards [p.deep.eventually (eventually_gt_atTop i),hq,p.sizes.eventually (alert_budget hk),
    p.slow.eventually (gt_mem_nhds (show 0 < aperture κ*(shrink q*shrink q^i) by positivity))]
    with n hi hh hN hn
  obtain ⟨x,hx⟩ := (p.valid n).reads
  refine (alert_price (v n) (p.valid n).observed.1.origin.regular hi hh
    (hx.mono ?_)).trans (hN _ (p.valid n).large)
  refine (mul_le_mul_of_nonneg_right hn.le (v n).radius_pos.le).trans ?_
  rw [mul_assoc,mul_comm (shrink q*shrink q^i)]
  exact mul_le_mul_of_nonneg_left ((v n).cellRadii hi).1 hb.le
end Critical.Shield.Spatial

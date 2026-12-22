import Critical.ContactEighthState
import Critical.TangentSlotLongTwin
import Critical.AnnulusFreeRareBack

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareBackdropFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusRareBackdropSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareBackdropBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusRareBackdropVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


local notation "R₀" => 2*A^11*rad j
open Shot Shot.Backheat

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem field_stripe_meas (hj : j < endIndex) (v : View (ord) N θ)
    (t : UnitTorus) (i : C₁) :
    Measurable (fun z => v.raw t (d.rowBackground hj.le z) i) := by
  let f (p : PT) z := (v.kernel (d.rowBackground hj.le z) p).re
  have hm : Measurable (Function.uncurry f) := by
    refine measurable_uncurry_of_continuous_of_measurable ?_ ?_
    · intro z
      exact Complex.continuous_re.comp (v.kernel_cont _)
    · intro p
      let g : UnitTorus → UnitTorusL2 := physicalHeatVector (show 0 < v.old/16 by linarith only [v.active])
      have h := (d.site hj.le).field_meas (g p.2)
      change Measurable (fun z => (⟪g p.1, -((d.site hj.le).field z (g p.2))⟫_ℂ).re)
      exact Complex.continuous_re.measurable.comp ((innerSL ℂ (g p.1)).continuous.measurable.comp h.neg)
  simp_rw [View.raw_stripe]
  exact measurable_const.mul hm.stronglyMeasurable.integral_prod_left.measurable

theorem background_charge (q : Plan β) :
    ∃ D : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A N θ M : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M)
      {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      Alarm.Thermal.Slender (Real.log (Tangent.Radii.radius N A θ j)) →
      ∀ (hp : GreenSum.Room N θ (GreenSum.roomCost β))
      (t : UnitTorus) (i : FreeSum.Cell (Tangent.Radii.order N A θ j)) (z : ℕ → Ω),
      |(d.exactView hj hp).raw t (d.rowBackground hj.le z) i| ≤ D := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨D,γ,hD,hγ,hv⟩ := window_price q.beta hc
  refine ⟨decayVolume hγ*D,?_⟩
  intro Ω _ P W φ B A N θ M m s w d j hj hs hp t i z
  let a := d.site hj.le
  let h := d.room.self_of_nhds
  let r := Tangent.Radii.radius N A θ j
  let p := s.scheduled d.fit d.small hj.le
  letI := d.slice_pos hj
  have hr := d.fit.pos hj.le
  have hi : -a.s = Real.log r := by change - -Real.log r = _; simp
  have he : Real.exp (-a.s) = r := by rw [hi,Real.exp_log hr]
  have hb : Decay.Prepared (a.b.V z) (Real.exp (-a.s)) heatCost := by
    rw [he]
    exact h.prior_prepared p.bound p.arc hr (d.site_time hj.le) z
  refine View.raw_stripe_bound _ _ _ _ hγ hD.le ?_
  intro u _
  rw [one_div,inv_order hj]
  have hx := hv a h.cube rfl (by rw [hi]; exact hs) z hb u
  dsimp only at hx
  rw [he] at hx
  refine (Complex.abs_re_le_norm _).trans ?_
  change ‖physicalHeatSmoothedKernel (warm_pos a.positive) (-a.field z) u‖ ≤ _
  rw [physicalHeatSmoothedKernel,ContinuousLinearMap.neg_apply,inner_neg_right,norm_neg]
  exact hx

include d in
omit [Nonempty Ω] in
theorem stripe_agreement (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hr : Regime C N θ) (hw : w ∈ Plate β J A)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A) :
    ∀ᵐ z ∂twins W (testing (R₀) (tile t i)),
      ∀ u : UnitTorusDomain, Screen.Supported u (testing ((R₀)/5) (tile t i)) →
      s.potentialAt (level s N θ j) w z.1 (u:UnitTorusL2) =
        s.potentialAt (level s N θ j) w z.2 (u:UnitTorusL2) := by
  obtain ⟨hi,_,ht⟩ := d.scheduled_radius hr hj.le
  have hu : A^8*Real.sqrt (s.grid.t (level s N θ j+1)) ≤ R₀ := by
    refine (mul_le_mul (pow_le_pow_right₀ (by linarith only [s.large] : 1 ≤ A)
      (by decide : (8:ℕ) ≤ 11)) ht (by positivity) (by have := s.pos; positivity)).trans_eq ?_
    ring
  filter_upwards [d.long_twin hw hi hB hφ hm ha hu (tile t i) 0] with z hz
  exact fun u h => hz.1 _ h

end Board
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 550000
variable {E : Type*} [NormedAddCommGroup E]
    {α : Type} {m m' : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {hm : m ≤ m₀}
    {X : α → E} {r D T : ℝ} {S : Set α}

theorem wider_pair [StandardBorelSpace α] [IsProbabilityMeasure μ]
    {F : α → ℝ} (hu : m ≤ m') (hb : m' ≤ m₀)
    (hi : Integrable F μ) (h : Bound (law μ (hu.trans hb)) 2 (fun v => F v.1 - F v.2) r) :
    Bound (law μ hb) 2 (fun v => F v.1 - F v.2) (r+r) := by
  let G := μ[F|m]
  have hg : Measurable[m] G := stronglyMeasurable_condExp.measurable
  have he := same μ hb (hg.mono hu le_rfl)
  have hc : Bound μ 2 (F - G) r := residual h (by decide) hi
  have ht := (hc.lift _ (first μ hb)).sub (hc.lift _ (second μ hb)) (by decide)
  have hd : (fun z : α × α => (F z.1 - G z.1)-(F z.2 - G z.2)) =ᵐ[law μ hb]
      fun z => F z.1-F z.2 := by
    filter_upwards [he] with z hz
    rw [hz,sub_sub_sub_cancel_right]
  exact ⟨ht.pos,ht.measured.congr hd,(eLpNorm_congr_ae hd.symm).trans_le ht.upper⟩

end Critical.Tangent.Even.Pieces.Twin
end


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareWindFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusRareWindSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareWindBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusRareWindVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


local notation "R₀" => 2*A^11*rad j
open Shot Shot.Backheat

private theorem storm_size {γ D r : ℝ} (hA : 1 ≤ A)
    (hr : 0 < r) (ho : r⁻¹ ≤ Real.exp (2*A)) (_hD : 0 ≤ D)
    (hd : D ≤ Real.exp A) (hg : 64 ≤ γ*A^10) :
    (r^2)⁻¹ * (D/r^6 * Real.exp (-(γ*((2*A^11*r)/r)))) ≤ Real.exp (-16*A) := by
  have ha : 0 ≤ A := by linarith
  rw [mul_div_cancel_right₀ _ hr.ne']
  calc
    _ = D*(r⁻¹)^8*Real.exp (-(γ*(2*A^11))) := by field_simp; exact Or.inl (by ring)
    _ ≤ Real.exp A*(Real.exp (2*A))^8*Real.exp (-(γ*(2*A^11))) := by gcongr
    _ ≤ _ := by
      rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hg ha,ha]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem stripe_variation (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁) {γ D : ℝ}
    (hA : 240 ≤ A) (ho : (ord:ℝ) ≤ Real.exp (2*A))
    (hD : 0 ≤ D) (hd : D ≤ Real.exp A) (hg : 64 ≤ γ*A^10)
    {z z' : ℕ → Ω}
    (h : ∀ p : PT, dist p.1 (tile t i) ≤ (R₀)/240 →
      let a := d.site hj.le
      ‖physicalHeatSmoothedKernel (warm_pos a.positive) (a.field z) p -
        physicalHeatSmoothedKernel (warm_pos a.positive) (a.field z') p‖ ≤
        D/(rad j)^6 * Real.exp (-(γ*((R₀)/rad j)))) :
    let V := fun y => (d.exactView hj hp).raw t (d.rowBackground hj.le y) i
    ‖V z - V z'‖ ≤ Real.exp (-16*A) := by
  let v := d.exactView hj hp
  letI := d.slice_pos hj
  have hr := d.fit.pos hj.le
  have h₁ : 1 ≤ A := by linarith
  have he : (rad j)⁻¹ ≤ Real.exp (2*A) := by rw [←inv_order hj,inv_inv]; exact ho
  have hi (y : ℕ → Ω) : Integrable (fun p => (v.kernel (d.rowBackground hj.le y) p).re) (π₀) :=
    (Complex.continuous_re.comp (v.kernel_cont _)).integrable_of_hasCompactSupport
      (μ:=π₀) (HasCompactSupport.of_compactSpace _)
  intro V
  unfold V
  rw [View.raw_stripe,View.raw_stripe,←mul_sub,←integral_sub (hi z).integrableOn (hi z').integrableOn,
    norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ((1/(ord:ℝ))^2)⁻¹),one_div,inv_order hj]
  refine le_trans ?_ (storm_size h₁ hr he hD hd hg)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_setIntegral_le_of_norm_le_const
    (C:=D/(rad j)^6 * Real.exp (-(γ*((R₀)/rad j)))) (measure_lt_top _ _) ?_).trans ?_
  · intro p hu
    have hu' := mem_ball.mp hu.1
    have ht : dist p.1 (tile t i) ≤ (R₀)/240 := by
      have ha := hA.trans (le_self_pow₀ h₁ (by decide : (11:ℕ) ≠ 0))
      linarith only [hu',hr,mul_le_mul_of_nonneg_right ha hr.le]
    rw [Real.norm_eq_abs,←Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hw := h p ht
    dsimp only at hw
    let a := d.site hj.le
    change ‖physicalHeatSmoothedKernel (warm_pos a.positive) (-a.field z) p -
      physicalHeatSmoothedKernel (warm_pos a.positive) (-a.field z') p‖ ≤ _
    simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.neg_apply,inner_neg_right,
      neg_sub_neg]
    rw [norm_sub_rev]
    exact hw
  exact mul_le_of_le_one_right (by positivity)
    ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)

omit [Nonempty Ω] in
theorem background_far (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ {A θ M J C : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M) {j : ℕ} (hj : j < Tangent.Radii.count N A θ)
    (hp : GreenSum.Room N θ (GreenSum.roomCost β)) (t : UnitTorus),
      Regime C N θ → w ∈ Plate β J A →
      Alarm.Thermal.Slender (Real.log (Tangent.Radii.radius N A θ j)) →
      ((Tangent.Radii.order N A θ j):ℝ) ≤ Real.exp (2*A) →
      letI := d.slice_pos hj
      DistantRows (OffBall.regions W) t
        (fun i z => (d.exactView hj hp).raw t (d.rowBackground hj.le z) i)
        N (N^2) (Real.exp (-14*A)) := by
  obtain ⟨U,hU⟩ := background_charge q
  obtain ⟨D,γ,hD,hγ,hv⟩ := Room.window_compare q
  filter_upwards [eventually_ge_atTop (16384:ℝ),eventually_ge_atTop U,eventually_ge_atTop D,
    eventually_ge_atTop (64/γ),eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency] with N hn hnU hnD hγN ht hφ hm ha₀
  intro A θ M J C s w d j hj hp t hr hw hs ho
  letI := d.slice_pos hj
  let r := Tangent.Radii.radius N A θ j
  let Q := 2*A^11*r
  let V i := fun z => (d.exactView hj hp).raw t (d.rowBackground hj.le z) i
  have ha := d.fit.low
  have ha' := d.fit.high
  have hn' : 0 < N := by linarith
  have hA : 240 ≤ A := by linarith
  have h₁ : 1 ≤ A := by linarith
  have hb : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2 :=
    (ht.trans ha).trans (le_self_pow₀ h₁ (by decide))
  have hd : D ≤ Real.exp A := by linarith only [hnD,ha,Real.add_one_le_exp A]
  have hg : 64 ≤ γ*A^10 := by
    rw [mul_comm]
    exact (div_le_iff₀ hγ).mp ((hγN.trans ha).trans (le_self_pow₀ h₁ (by decide)))
  have hni : U ≤ N^2 := hnU.trans (le_self_pow₀ (by linarith) (by decide))
  have hv₁ (i) : Measurable (V i) := d.field_stripe_meas hj _ _ _
  have hv₂ (i) : Bound (ν₀) 2 (V i) (N^2) := by
    refine Capped.bound ?_ (hv₁ i).aestronglyMeasurable
    have hc : Bound (ν₀) 2 (fun _ => N^2) (N^2) :=
      Bound.constant (by rw [Real.norm_of_nonneg (sq_nonneg N)])
    refine hc.capped.major (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg N),Real.norm_eq_abs]
    exact (hU d hj hs hp t i z).trans hni
  refine ⟨hv₂,?_⟩
  intro h i j' hj'
  have hr' := d.fit.pos hj.le
  have hq : Q < dist (tile t i) (tile t j')/3 := by
    unfold FreeSum.separation at hj'
    rw [one_div, inv_order hj] at hj'
    have h₁ := (lt_div_iff₀ hr').mp hj'
    have h₂ := pow_le_pow_left₀ s.pos.le ha' 11
    rw [mul_pow] at h₂
    have h₃ := mul_le_mul_of_nonneg_right hn (show 0 ≤ N^11 by positivity)
    have h₄ : 6*A^11 ≤ N^12 := by
      rw [show (12:ℕ) = 11 + 1 by decide,pow_add,pow_one]
      linarith only [h₂,h₃,pow_nonneg hn'.le 11]
    unfold Q r
    linarith only [h₁,mul_le_mul_of_nonneg_right h₄ hr'.le]

  let μ := twins W (testing Q (tile t i))
  have hk : Bound μ 2 (fun z => V i z.1 - V i z.2) (Real.exp (-16*A)) := by
    have hk : Bound μ 2 (fun _ => Real.exp (-16*A)) (Real.exp (-16*A)) :=
      Bound.constant (by rw [Real.norm_of_nonneg (Real.exp_pos _).le])
    have hm' : Measurable (fun z : (ℕ → Ω) × (ℕ → Ω) => V i z.1 - V i z.2) :=
      ((hv₁ i).comp measurable_fst).sub ((hv₁ i).comp measurable_snd)
    refine Capped.bound (hk.capped.major ?_) hm'.aestronglyMeasurable
    filter_upwards [d.stripe_agreement hj t i hr hw hb (hφ.trans ha) (hm.trans ha) (ha₀.trans ha)]
      with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply d.stripe_variation hj hp t i hA ho hD.le hd hg
    intro p hu
    let σ := s.scheduled d.fit d.small hj.le
    have hx := hv (d.room.self_of_nhds) σ.bound σ.arc hs
      (x:=tile t i) (R:=Q) (by unfold Q r; positivity) hz p hu
    dsimp only at hx
    rw [Real.exp_log hr'] at hx
    exact hx
  have hu := (OffBall.regions W).mono (closedBall_subset_ball (x:=tile t i) hq)
  refine (Twin.wider_pair hu (h _) ((hv₂ i).integral (by decide)) hk).mono ?_
  rw [←two_mul,show -14*A = (2*A)+(-16*A) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [h₁,Real.add_one_le_exp (2*A)]) (Real.exp_pos _).le

end Board
end Gauge
end Critical.Shield.Method.Vary

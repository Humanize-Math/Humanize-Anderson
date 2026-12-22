import PaperAlignment.CrudeExact
import PaperAlignment.CrudeNeighbour

/-! Local recovery on a physical mesh arc from only the input data
within the prescribed ball. The approximant is the same at both orders. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeLocalityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ

theorem paper_crude_locality (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (hp : 0 < p) :
    ∃ γ > (0:ℝ), ∃ c : ℝ, 0 < c ∧ ∀ M₀ : ℝ, ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {j : ℕ} (hj : j < s.grid.k)
        {t : ℝ} (ht : t ∈ s.grid.arc j), -A ≤ t →
        (∀ i < k, Tangent.Radii.radius N A θ i ≤ Real.exp t) →
      ∀ (x : PT) (u : ℝ), 16*A^2 ≤ u →
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (Metric.closedBall x.1 (u*Real.exp t))).space] Y ∧
        ∀ r : ℕ, r ≤ 2*p →
        Bound ((ν₀).restrict (d.room.self_of_nhds.safe j)) r (fun z => d.rowEntry hk X hj.le ht x z - Y z)
          (Real.exp (c*A-γ*u)*H) := by
  obtain ⟨γ,hγ,hy⟩ := Room.wide_aperture q Ω
  obtain ⟨c,hc,he⟩ := high_moments W φ m B family.profiles hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hy.and (switch_ready W φ m B))
  refine ⟨γ/32,by positivity,c+233,by positivity,?_⟩
  intro M₀
  filter_upwards [he,eventually_ge_atTop T,eventually_ge_atTop (32769:ℝ),
    eventually_ge_atTop (20*m.dependency),eventually_ge_atTop (3*nearThreshold m φ M₀)]
    with N h hT' hN hD hM
  intro A θ M C J s w d hM' g hw hv X H hf hs k hk j hj t ht ht' hi x u hu
  have hA := hN.trans d.fit.low
  have ha : A/2 ≤ -w.1 := by linarith only [hw.1,hA]
  have hH : 0 < H := pos_of_mul_pos_right
    (lt_of_lt_of_le (Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X) hs) (Real.exp_pos _).le
  have hhi := h d ha hv X hf hs
  have hL : (20*m.dependency)*A*Real.exp t ≤ u*Real.exp t :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hD.trans d.fit.low) s.pos.le).trans
      (by nlinarith only [hu,sq_nonneg A])) (Real.exp_pos _).le
  have hF : 3*nearThreshold m φ M ≤ A := by
    unfold nearThreshold at hM ⊢
    linarith only [hM,hM',le_abs_self M₀,d.fit.low]
  have hr := zone_quadratic (t:=t) g (nearThreshold_pos m φ M).le d.fit.low hF
    (show 2*A^2 ≤ u by linarith only [hu,sq_nonneg A])
  have ht'' : (Real.exp t)^2 ≤ (Real.sqrt N*Real.exp t)^2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le
      (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_sqrt.mpr d.fit.positive.le)) 2
  have hrad : Tangent.Radii.radius N A θ k ≤ Real.sqrt ((Real.sqrt N*Real.exp t)^2) := by
    rw [Real.sqrt_sq (by positivity)]
    exact d.prefix_radius g hk ht' hi
  by_cases hfull : 5 ≤ u*Real.exp t
  · obtain ⟨Y,hY,hy⟩ := d.exact_local g hk X hw hj ht ht'' hrad hr hL x hfull
    exact ⟨Y,hY,fun r _ => (hy r).mono (by positivity)⟩
  obtain ⟨h₁,h₂⟩ := hT A (hT'.trans d.fit.low)
  have he := h₁ d.room.self_of_nhds hj.le ht (h₂ s) (u/8/2)
    (by linarith only [hu]) (by linarith only [hfull])
  let D := 4096*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*(u/8/2))))*(4*(Real.exp (c*A)*H))
  have hcost : 2*D ≤ Real.exp ((c+233)*A-γ/32*u)*H := by
    have hh : D ≤ Real.exp ((c+232)*A-γ/4*(u/8))*H :=
      separation_exp (by linarith only [hA]) hH.le
    refine (mul_le_mul (show 2 ≤ Real.exp A by linarith only [hA,Real.add_one_le_exp A])
      hh (by unfold D;positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [←mul_assoc,←Real.exp_add]
    ring_nf
  suffices hh : ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (Metric.closedBall x.1 (u*Real.exp t))).space] Y ∧
      Bound ((ν₀).restrict (d.room.self_of_nhds.safe j)) (2*p) (fun z => d.rowEntry hk X hj.le ht x z - Y z) (2*D) by
    obtain ⟨Y,hY,hb⟩ := hh
    refine ⟨Y,hY,?_⟩
    intro r hr
    have hsafe := d.room.self_of_nhds.safe_meas hj.le
    have hu := (((hb.mono hcost).indicator hsafe).limit hr).upper
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hsafe] at hu
    exact ⟨by positivity,hb.measured,hu⟩
  by_cases hx : dist x.1 x.2 ≤ 32769*(u/8/2/32769*Real.exp t)
  · exact d.localized_row g hk X hw hj ht ht'' hrad hr hL x he hx
      (by linarith only [hx,dist_nonneg (x:=x.1) (y:=x.2)]) hH hhi (by omega)
  have hm : 32769 ≤ A^2 := hA.trans (le_self_pow₀ (by linarith only [hA]) (by decide))
  have hR : Real.exp t ≤ u/8/2/32769*Real.exp t :=
    le_mul_of_one_le_left (Real.exp_pos _).le
      ((one_le_div (by norm_num : (0:ℝ) < 32769)).mpr (by linarith only [hm,hu]))
  have hfar := d.distant_row hk hj ht x hhi (by omega) he hR (lt_of_not_ge hx) hH
  refine ⟨fun _ => 0,measurable_const,?_⟩
  simp only [sub_zero]
  exact (hfar.bound (d.rowEntry_measured hk X hj.le ht x)).mono
    (le_mul_of_one_le_left (by positivity) (by norm_num))

#print axioms paper_crude_locality
end Board
end Gauge
end Critical.Shield.Method.Vary

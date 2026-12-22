import Critical.SpatialRestartLeg
import Critical.TangentSlotPulseLegs
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartPerturbFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartPerturbSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartPerturbBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartPerturbVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem leg_size {r κ t L : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    {p : UnitTorus} {f : UV} (hf : LocalLeg ht f p r κ L) :
    ‖f‖ ≤ L := by
  obtain ⟨u,hh,rfl⟩ := hf
  refine ((torusFourierHeat t ht.le).le_opNorm u).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans ?_)
  refine le_trans ?_ hh
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [weight_eval (screeningDistanceWeight p r κ) u] with y hy
  rw [hy]
  refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr ?_)
  exact le_trans (by positivity) (screeningDistanceWeight_bounds p y hr hu hk.le).1

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem perturb_price {T : Op} {a b : UV} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) :
    ‖⟪a,T b⟫_ℂ‖ ≤ x*(‖T‖*y) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul ha
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans ha))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem leg_perturb {r κ t L E : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    {x p q : UnitTorus} (hp : dist p x ≤ r) (hq : dist q x ≤ r)
    {f g f' g' : UV} (hf : LocalLeg ht f' p r κ L) (hg : LocalLeg ht g' q r κ L)
    (h₁ : ‖f-f'‖ ≤ L*E) (h₂ : ‖g-g'‖ ≤ L*E) (hE : E ≤ 1)
    (T : Op) :
    ‖⟪f,T g⟫_ℂ‖ ≤
      (Real.exp κ*L)^2 * Real.sqrt (Shot.Thermal.energy ht T (taperLeg x r κ) (taperLeg x r κ)) +
      3*L^2*E*‖T‖ := by
  have ha := leg_size ht hr hu hk hf
  have hb := leg_size ht hr hu hk hg
  have hc : ‖g‖ ≤ 2*L := by
    have hh := (norm_add_le (g-g') g').trans (add_le_add h₂ hb)
    rw [sub_add_cancel] at hh
    exact hh.trans (by rw [two_mul]; exact add_le_add (mul_le_of_le_one_right ((norm_nonneg _).trans hb) hE) le_rfl)
  have he : ⟪f,T g⟫_ℂ =
      (⟪f',T g'⟫_ℂ + ⟪f',T (g-g')⟫_ℂ) + ⟪f-f',T g⟫_ℂ := by
    rw [map_sub,inner_sub_right,inner_sub_left]; abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (leg_pair ht hr hu hk hp hq hf hg T) (perturb_price ha h₂)))
    (perturb_price h₁ hc)).trans_eq ?_)
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem normal_return (a b : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) :
    Shot.returned a b z (Shot.normalPulse a x) = ((a.base⁻¹:ℝ):ℂ) •
      Shot.returned a b z (Reading.pulse a x) := by
  unfold Shot.returned Shot.normalPulse Reading.pulse
  rw [map_smul,map_smul,smul_sub]

theorem old_pulse_norm (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (z : ℕ → Ω) (p : PT) :
    let a := d.site hk
    let b := d.site (hi.trans hk)
    let input (x : UnitTorus) := Shot.returned a b z (Shot.normalPulse a x)
    ‖d.oldPulse hk hi X z p‖ =
      a.S^3*b.base^2*‖⟪input p.1,d.current (hi.trans hk) (hi.trans hk) X z (input p.2)⟫_ℂ‖ := by
  let a := d.site hk
  let b := d.site (hi.trans hk)
  have ha := a.positive
  have hb := a.base_pos
  dsimp only [oldPulse]
  rw [normal_return,normal_return,map_smul,inner_smul_left,inner_smul_right,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_mul,norm_mul,
    Complex.conj_ofReal,Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ (d.site hk).S^3 / (d.site hk).base^2 by exact div_nonneg (pow_nonneg ha.le _) (sq_nonneg _)),
    Real.norm_of_nonneg (show 0 ≤ (d.site hk).base⁻¹ from inv_nonneg.mpr hb.le)]
  rw [div_eq_mul_inv,←inv_pow]
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary

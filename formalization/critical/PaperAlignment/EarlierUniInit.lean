import PaperAlignment.InitialPhysical
import PaperAlignment.SpeedCoefficient
import PaperAlignment.AmplitudeChart

/-! Leading coefficient at the origin and admissibility of both matched slopes at every restart. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniInitUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Room

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open Tangent.Origin
variable {ε Λ : ℝ}

theorem uni_init_close {x : State} (hx : Trajectory.Body.Safe β J L x)
    (hβ : β ≤ 1) (hN : 4096 ≤ N) (hl : N ≤ L) :
    |(2*Real.pi^2)⁻¹-leading x| ≤ 36*N^(-1/50:ℝ) := by
  have hn : 1 ≤ N := by linarith
  have hL : 0 < L := (zero_lt_one.trans_le hn).trans_le hl
  have he : 1/Real.sqrt L ≤ 1/64 :=
    one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le (by linarith only [hN,hl]))
  have hxy : dist (kinetic x) (kinetic 0) ≤ 1/Real.sqrt L := by
    rw [map_zero,dist_zero_right]; exact hx.small
  have hc : ‖kinetic x‖ ≤ 1/8 := hx.small.trans (he.trans (by norm_num))
  obtain ⟨hd,hu⟩ := leading_le hx hβ hL
  have heq : leading 0 = (2*Real.pi^2)⁻¹ := by
    simpa [Amplitude.state] using Amplitude.scalar_leading 1 0 0
  rw [← heq]
  refine (leading_close hd hu (cube _ hc) hxy he).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (zero_lt_one.trans_le hn))
    (Real.sqrt_le_sqrt hl)).trans ?_
  rw [Real.sqrt_eq_rpow,one_div,← Real.rpow_neg (zero_lt_one.trans_le hn).le]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

/-- A single deterministic pair works in the initial estimates and in
every earlier-boundary estimate. The two zeros identify this pair uniquely. -/
def UniInit (d : Board s w N θ M) (C Λ ε : ℝ) : Prop :=
  let T := s.measurements d.fit d.small d.room (d.price d.cumulant d.fourth)
  let g := w.2.1.2.1
  let s₀ := Tangent.Radii.radius N A θ 0
  let ℓ := s₀ / Real.exp w.1
  ∃ a b : ℝ,
    |s₀^2*a| ≤ A ∧ |b| ≤ A ∧
    s₀^2*|a| ≤ 2*C*(g*ℓ^2)^2 ∧
    |b+(2*Real.pi^2)⁻¹*(g^2)^2| ≤ (C+36)*(g^2)^2*N^(-1/50:ℝ) ∧
    |b+leading w.2.1*(g^2)^2| ≤ C*(g^2)^2*N^(-1/50:ℝ) ∧
    T.m 0 (1,s₀^2*a,b,0) = 0 ∧ T.b 0 (1,s₀^2*a,b,0) = 0 ∧
    initialData T (s₀^2*a) b C g (g*N^(-1/50:ℝ)) ε Λ ∧
    Shooting.trialRows T (s₀^2*a) b g (ε/2) ∧
    ∀ a' b', T.m 0 (1,s₀^2*a',b',0) = 0 → T.b 0 (1,s₀^2*a',b',0) = 0 →
      a' = a ∧ b' = b

theorem uni_init (hp : w ∈ Plate β J A) (h : Regime C N θ)
    (hN : 4096 ≤ N) (hC : C+1 ≤ N) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (hi : d.initialDirections C Λ ε) :
    d.UniInit C Λ ε := by
  obtain ⟨a,b,ha,hb,hrest⟩ := hi
  have hc : 0 ≤ C := h.ready.constant
  have hn := h.ready.large
  have ht := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num : (-1/50:ℝ) ≤ 0)
  have hgu : w.2.1.2.1 ≤ 1 := (h.weak hg hq).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have hq' : (w.2.1.2.1^2)^2 ≤ 1 := pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hg.le hgu)
  have hu : β ≤ 1 := d.small.trans (by norm_num)
  have hm := (leading_le hp.2.2 hu (s.pos.trans_le hp.1)).2
  have hd := uni_init_close hp.2.2 hu hN (d.fit.low.trans hp.1)
  refine ⟨a,b,?_,?_,ha,?_,hb,hrest⟩
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine ha.trans (le_trans ?_ d.fit.low)
    simpa only [Tangent.Radii.amplitude,Tangent.Radii.stretch,neg_neg] using
      h.short_bound d.fit hp.1 (Plate.limits hp s.pos.le).2 hq
  · have hb' : |b + leading w.2.1*(w.2.1.2.1^2)^2| ≤ C :=
      hb.trans ((mul_le_of_le_one_right (by positivity) ht).trans (mul_le_of_le_one_right hc hq'))
    have hl : |leading w.2.1*(w.2.1.2.1^2)^2| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (w.2.1.2.1^2))]
      exact (mul_le_of_le_one_left (sq_nonneg _) hm).trans hq'
    obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
    obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb'
    exact abs_le.mpr ⟨by linarith only [hb₁,hl₂,hC,d.fit.low],by linarith only [hb₂,hl₁,hC,d.fit.low]⟩
  · have hx := mul_le_mul_of_nonneg_right hd (sq_nonneg (w.2.1.2.1^2))
    rw [← abs_of_nonneg (sq_nonneg (w.2.1.2.1^2)),← abs_mul] at hx
    rw [abs_of_nonneg (sq_nonneg (w.2.1.2.1^2))] at hx
    rw [show b+(2*Real.pi^2)⁻¹*(w.2.1.2.1^2)^2 = (b+leading w.2.1*(w.2.1.2.1^2)^2)+
       ((2*Real.pi^2)⁻¹-leading w.2.1)*(w.2.1.2.1^2)^2 by ring]
    exact (abs_add_le _ _).trans ((add_le_add hb hx).trans_eq (by ring))


end Board
end Gauge
end Critical.Shield.Method.Vary
end
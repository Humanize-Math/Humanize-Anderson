import Critical.TangentStartZonesBound

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchZonesReadyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchZonesReadyTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

open Shield.Alarm.OffBall.Collar

theorem zone_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hu : β ≤ 1/100000000) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w) (p : Fit N A θ),
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → r.Zones h C σ := by
  obtain ⟨C,hC,hc⟩ := Start.regular (Ω := ℕ → Ω) q.beta
  obtain ⟨F,u,-,hu',hf⟩ := Start.free_tail (Ω := ℕ → Ω) (δ := β)
  obtain ⟨V,v,-,hv,hr⟩ := Start.resolved_tail (Ω := ℕ → Ω) q.beta
    (by unfold heatCost;positivity : 0 ≤ heatCost)
  let D := (q.setup.potential+1)*startFactor B
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((zone_fee q.beta C D).and
    ((zone_exp q.beta hu' F).and ((zone_exp q.beta hv V).and
      ((zone_count q.beta q.setup.loss.K).and (small_sections q.setup.beta)))))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (startFactor B),velocity_allowance W φ m B] with N hn hl hh hg
  intro A θ s w h p r σ j ha
  have hp := s.pos
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  let b := h.contact r.bound r.arc
  have ht : b.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hi : j < s.grid.k := Shot.initial_index p hu s
  have hσ : Real.sqrt b.S = σ := ht ▸ Real.sqrt_sq hs.le
  have ht₀ : s.grid.t j ≤ σ^2 := (s.grid.onArc r.bound r.arc).before.trans_eq ht
  have ht₁ := Real.sqrt_le_iff.mpr ⟨hs.le,ht₀⟩
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,h₆,h₇,h₈⟩ := hU A (hn.trans p.low)
  have he : σ ≤ 1 ∧ 2*Real.pi*σ ≤ 1 := hσ ▸ h₈ _ (s.grid.onArc r.bound r.arc).short
  have hy := hc b (ht.le.trans (pow_le_one₀ hs.le he.1))
  have hR : b.S*s.reserve ≤ D*A := by
    rw [reserve,ht,show σ^2*((q.setup.potential+1)/s.startTime) =
      (q.setup.potential+1)*(σ^2/s.startTime) by ring]
    exact (mul_le_mul_of_nonneg_left (radius_ratio s p)
      (by linarith only [q.setup.bound])).trans_eq (mul_assoc _ _ _).symm
  have hD := nonneg_of_mul_nonneg_left ((mul_nonneg b.positive.le
    (reserve_nn s)).trans hR) hp
  have hA := radius_cover s p (hl.trans p.low) (hh.trans p.low)
  have hq := h₇ ((Nat.cast_le.mpr hi.le).trans s.grid.count)
  have hh' : (allowance β A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
  have hh₀ : 0 ≤ (allowance β A)⁻¹ := inv_nonneg.mpr (zero_le_one.trans h₁)
  refine ⟨hy,hp,h₁,hD,hR,h₂,h₃,h₄,hg s p j hi ht₀,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨Z,hZ,hz,he'⟩ := h.sparse_sheet hi.le ha (Real.exp_pos _).le
      (by positivity : 0 < A^4) hA ht₁ x
    refine ⟨Z,hZ,hz.trans (hq.trans ?_),he'⟩
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hh₀ hh' (by decide)
  · intro f x
    obtain ⟨Z,hZ,hz,he'⟩ := h.sparse_velocity f hi.le ha (Real.exp_pos _).le
      (by positivity : 0 < A^4) hA ht₁ x
    exact ⟨Z,hZ,hz.trans hq,he'⟩
  · intro x z
    exact ⟨hy.free x,(hf hs he.1 he.2 h.cube b rfl ht x (A^2)).trans
      (h₅.trans (pow_le_of_le_one hh₀ hh' (by decide)))⟩
  · intro x z
    exact ⟨hy.actual x z,(hr hs he.1 he.2 h.cube b rfl ht z
      (h.prior_prepared r.bound r.arc hs ht z) x (A^2)).trans h₆⟩

end Shot
end Gauge
end Critical.Shield.Method.Vary

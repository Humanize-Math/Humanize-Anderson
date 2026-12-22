import Critical.SpatialRestartOrbitFrostMix
import Critical.SpatialRestartOrbitFrostRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frostChargesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance frostChargesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frostChargesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


local notation "head₁" => s.grid.firstFace y




theorem frost_quiet (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hd : DecisionJets W φ m B)
    (a₀ : FrostLensCharges q) (hθ : 0 < θ) (c D : ℝ) :
    ∀ᶠ A in atTop, ∀ {H Y : ℝ} {w : Input} {s : Gauge W φ m B A}
      {h : s.Room w} {D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      A ≤ -w.1 → 0 < H → H ≤ Y →
      ∀ {k : ℕ} {X : Column} {v : Input} {a : ℝ}, b.EarlierSize k X v a H c →
      ∀ {l : ℕ} (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      t ∈ Set.Ico (-A/100) (-β*A) → s.grid.firstFace (b.grid.atTime k) ≤ l →
      ∀ r : s.Shot (t-32*Real.log A),
      HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe (s.grid.firstFace (t-32*Real.log A))))
        (b.earlierMark k X v a r) (h.contact r.bound r.arc).positive Y →
      ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t →
      ∀ R ∈ Icc (Real.exp t) (D*A*Real.exp t),
      let Q := terminalCalm h (s.grid.firstFace (t-32*Real.log A)) l p.1 t
      let V := h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p
      let S := (h.contact r.bound r.arc).S
      let B₀ := frostTransfer a₀ A c H S t Y R
      S⁻¹ ≤ Real.exp A^6 ∧ S ≤ Real.exp t^2 ∧ Real.exp t^2/S ≤ A^64 ∧
      (R/240 ≤ dist p.1 p.2 → Capped ((ν₀).restrict Q) 4 V B₀) ∧
      (80*(A^(θ/2:ℝ))*Real.exp t ≤ R →
        Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
          (2*B₀)) := by
  have he := tendsto_rpow_atTop (half_pos hθ)
  filter_upwards [frost_test q Ω a₀ c D,switch_ready W φ m B,
    eventually_ge_atTop (128:ℝ),eventually_ge_atTop (1/β),eventually_ge_atTop m.dependency,
    eventually_ge_atTop (2*D),eventually_ge_atTop (2*Real.pi/β),
    he.eventually (eventually_ge_atTop (2*φ.radius)),
    he.eventually (eventually_ge_atTop m.d.φ.radius)]
    with A h₀' h₁' hn hN ha hD hπ hφ hm H Y w s h D₀ b hs hw hH hY
      k X v a hv l hl t ht hy hk r hrow p hp R hz Q V S B₀
  obtain ⟨hi,_,_⟩ := terminal_past_time hl ht r
  have hr := h₁' s
  have hβ : 1/β ≤ Real.exp A := hN.trans (by linarith only [Real.add_one_le_exp A])
  have hq := q.beta
  have ha' := s.pos
  have hA' : 1 ≤ A := by linarith only [hn]
  have hd' : D*A*Real.exp t ≤ A^3*Real.exp t/2 := by
    have hh := mul_le_mul_of_nonneg_right hD ha'.le
    have hh' : 2*(D*A) ≤ A^3 := by
      linarith only [hh,pow_le_pow_right₀ hA' (by decide : 2 ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_right hh' (Real.exp_pos t).le]
  have hsmall : Alarm.Thermal.Slender t := by
    have hπ' := (div_le_iff₀ hq).mp hπ
    refine ⟨Real.exp_le_one_iff.mpr (by nlinarith only [hy.2,ha',hq]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hy.2,Real.add_one_le_exp (-t)]
  have hs₀ : (h.contact r.bound r.arc).S⁻¹ ≤ Real.exp A^6 := by
    have hh' := hr.2.2 h r.bound r.arc
    change (RealAxis.HeatSymbol.time (-(t-32*Real.log A)))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hh'.start

  obtain ⟨hlag,hb,hb'⟩ := terminal_time h r (by linarith only [hn])
  have hf : 128*(h.contact r.bound r.arc).S ≤ Real.exp t^2 := by
    have hu : 128 ≤ A^32 := hn.trans (le_self_pow₀ hA' (by decide : (32:ℕ) ≠ 0))
    have hg := pow_le_pow_left₀ (by positivity) hlag 2
    rw [mul_pow] at hg
    change 128*RealAxis.HeatSymbol.time (-(t-32*Real.log A)) ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact (mul_le_mul_of_nonneg_right
      (hu.trans (le_self_pow₀ (by linarith only [hu]) (by decide : (2:ℕ) ≠ 0)))
      (sq_nonneg _)).trans hg
  have hv' := h₀' b hr r hv hH hY hrow
    (by linarith only [hy.2,Real.log_nonneg hA']) hlag hz.1 hz.2
  refine ⟨hs₀,by unfold S; linarith only [hb,(h.contact r.bound r.arc).positive],hb',?_,?_⟩
  · intro hx
    exact b.frost_remote hd hs r hi hl ht hv hH hr hβ hsmall a₀ hf hv' p (hp.trans hd') hx
  intro hu
  have hR' : R ≤ A^3*Real.exp t := by linarith only [Real.exp_pos t,hz.1,hz.2,hd']
  have he' := b.terminal_agree hd hs k X v a hw hl ht hk hθ hφ hm ha hu p.1 r hR'
  exact (b.frost_mix hd hs r hi hl ht hw hk hθ hφ hm ha hu hv hH hr hβ hsmall a₀ hf hv' p
    (hp.trans hd') (he'.mono fun _ hz h₁ h₂ f h' => (hz h₁.1 h₂.1 h₁.2 h₂.2 f h').1)).2

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary


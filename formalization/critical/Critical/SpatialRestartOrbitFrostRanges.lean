import Critical.SpatialRestartOrbitFrostRange
import Critical.SpatialRestartOrbitFrostQuiet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frostRangeUseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance frostRangeUseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frostRangeUseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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




theorem frost_ranges (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hd : DecisionJets W φ m B)
    (a₀ : FrostLensCharges q) (hθ : 0 < θ) (c D : ℝ) (o : ℕ) :
    ∀ᶠ A in atTop, ∀ {H ρ : ℝ} {w : Input} {s : Gauge W φ m B A}
      {h : s.Room w} {D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      A ≤ -w.1 → 0 < H → 0 ≤ ρ → ρ ≤ a₀.κ/3000 → ρ*D ≤ β/128 →
      ∀ {k : ℕ} {X : Column} {v : Input} {a : ℝ}, b.EarlierSize k X v a H c →
      ∀ {l : ℕ} (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      t ∈ Set.Ico (-A/100) (-β*A) → s.grid.firstFace (b.grid.atTime k) ≤ l →
      h.Activation l (Real.exp (-β*A)) → ∀ r : s.Shot (t-32*Real.log A),
      HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe (s.grid.firstFace (t-32*Real.log A))))
        (b.earlierMark k X v a r) (h.contact r.bound r.arc).positive (A^o*H) →
      ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t →
      ∀ R ∈ Icc (Real.exp t) (D*A*Real.exp t),
      let V := h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p
      let S := h.safe l
      let B₀ := frostRange A H ρ R t o
      Capped ((ν₀).restrict S) 8 V (Real.exp (β*A/128)*H/(radiusTime t)^3) →
        (R/240 ≤ dist p.1 p.2 → Capped ((ν₀).restrict S) 4 V (B₀+B₀)) ∧
        (80*(A^(θ/2:ℝ))*Real.exp t ≤ R →
          Capped ((twins W (testing R p.1)).restrict (S ×ˢ S)) 4 (fun z => V z.1 - V z.2)
            (2*B₀ + 2*B₀)) := by
  filter_upwards [frost_quiet W φ m B hd a₀ hθ c D,
    Room.terminal_faults (W:=W) (φ:=φ) (B:=B) m 34,frost_range a₀ c D,
    eventually_ge_atTop (1:ℝ)] with A hf hh hc ha H ρ w s h D₀ b hs hw hH hρ hκ hb
    k X v a hv l hl t ht hy hk hact r hrow p hp R hz V S B₀ h₈
  have ha' := s.pos
  have hq := q.beta
  obtain ⟨_,hgap,_⟩ := terminal_past_time hl ht r
  obtain ⟨E,hE,hp',h₀''⟩ := hh h hl ht hact hgap p.1
  have hsub : S ∩ Eᶜ ⊆ terminalCalm h (s.grid.firstFace (t-32*Real.log A)) l p.1 t :=
    fun z hz => ⟨hz.1,h₀'' z hz.2⟩
  have hY := le_mul_of_one_le_left hH.le (one_le_pow₀ ha (n:=o))
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf b hs hw hH hY hv hl ht hy hk r hrow p hp R hz
  have hm : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hy.2,ha',hq])
  obtain ⟨hcost,hdec⟩ := hc o hH.le (h.contact r.bound r.arc).positive h₂ hm h₁ h₃
    ((Real.exp_pos _).le.trans hz.1) hz.2 hρ hκ hb
  have he : (ν₀).real E ≤ Real.exp (-(β*A/4)) :=
    (le_mul_of_one_le_left measureReal_nonneg one_le_two).trans hp'
  constructor
  · intro hx
    exact Twin.restored (A:=β*A) h₈ (h.safe_meas hl.le) hE hsub he
      ((h₄ hx).mono hcost) hdec
  intro hu
  refine Twin.restored_pair (A:=β*A) h₈ (h.safe_meas hl.le) hE hsub hp'
    ((h₅ hu).mono (mul_le_mul_of_nonneg_left hcost zero_le_two)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hdec zero_le_two

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary


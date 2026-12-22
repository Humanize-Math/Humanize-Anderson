import Critical.SpatialRestartMacroSensor
import Critical.TransitFlatIdentity
import Critical.TransitCloudPadded
import Critical.AnnulusFrozenCallback

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroImportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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
local instance macroImportSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroImportBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

section
local notation "η₁" => (1/100000000 : ℝ)

variable {b}

theorem EarlierSize.full (hE : b.EarlierSize k X v a H c)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (hr : ReadySwitch s)
    (hβ : 1/β ≤ Real.exp A) (hf : h.Port hl ht γ) (p : Ends) :
    Capped (ν₀) 128 (h.terminalLive hl ht v ((b.terminalMotion k X).response l) a p)
      (24*Real.exp A^28*(3*Real.exp (c*A)*H)) := by
  let r := h.contact hl ht
  obtain ⟨Y,hY,hy⟩ := hE.total hl
  have hh : r.S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-t))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact (hr.2.2 h hl ht).start
  refine hY.capped.weighted (by positivity) ?_
  filter_upwards [hy] with z hY
  have hu : ‖r.G z‖ ≤ Real.exp A :=
    (r.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      (h.observation_time hl ht) q.beta.le).trans hβ)
  have h₂ := (Shot.marked_price r z v.2.1 (b.earlierJet k X v a l z)
      (Real.one_le_exp_iff.mpr s.pos.le) hu ((hr.2.2 h hl ht).bare z) hh).trans
    (mul_le_mul_of_nonneg_left (hY.trans (le_abs_self _)) (by positivity))
  rw [Room.terminalLive,norm_neg]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hf.bounded z p.1)
    (((Shot.markedLeg r z v.2.1 (b.earlierJet k X v a l z)).le_of_opNorm_le h₂ _).trans
      (mul_le_mul_of_nonneg_left (hf.size p.2) (by positivity))) (norm_nonneg _)
    (by positivity)).trans_eq (by rw [Real.norm_eq_abs]; ring))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_release (m : Method q.setup) {E F : Set (ℕ → Ω)}
    {U : Z₀ → ℂ} (ha : 1 ≤ A) (hH : 0 ≤ H) (he : MeasurableSet E)
    (hh : MeasurableSet F) (hf : (ν₀).real F ≤ Real.exp (-(56*(historyExponent m+512))*A))
    (hU : Capped (ν₀) 128 U (24*Real.exp A^28*(3*Real.exp ((2*historyExponent m+60)*A)*H)))
    (hT : Capped ((ν₀).restrict (E ∩ Fᶜ)) 16 U Y) :
    Capped ((ν₀).restrict E) 8 U (Y+H) := by
  have hu := release_early hT (he.inter hh.compl) (by decide : 8 ≤ 16)
  have hv := (slot_exception hh hU).mono (slot_rate (historyExponent_nonneg m) ha
    measureReal_nonneg hf hH)
  have hr := release_early (hv.mono_measure (Measure.restrict_le_self (s:=E))) he
    (by decide : 8 ≤ 16)
  refine ((hu.add hr (by decide)).mono_measure Measure.restrict_le_self).major ?_
  filter_upwards [ae_restrict_mem he] with z hz
  by_cases hx : z ∈ F
  · simp [Set.indicator,hz,hx]
  · simp [Set.indicator,hz,hx]

end

section
local notation "η₁" => (1/100000000 : ℝ)

theorem terminal_reserve (m : Method q.setup) :
    2*historyExponent m+60+40 ≤ heatReserve m := by
  have hh : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  unfold heatReserve
  linarith only [hh,le_abs_self (crudePrice m),historyExponent_nonneg m,q.beta]

theorem terminal_lift {g : ℝ} (hg : 0 < g) (n : ℕ) (ε : ℝ) :
    ∀ᶠ A in atTop, ∀ {N H : ℝ}, 1 ≤ N → N ≤ A → 0 ≤ H →
      A^(thermalLift n)*(H+(((2*n:ℕ):ℝ)+1)*
        (A^(12+thermalSpan n*3)*(Real.exp (ε*N^((η₁)/2))*H))) ≤ Real.exp (g*A)*H := by
  let V := (((2*n:ℕ):ℝ)+1)
  filter_upwards [terminal_exp_poly 2 (thermalLift n) hg,
    terminal_amplify hg ε (2*V) (thermalLift n+(12+thermalSpan n*3))]
    with A ha hu N H hn hr hh
  have hp := hu hn hr hh
  rw [pow_add] at hp
  unfold V at hp
  linarith only [hp,mul_le_mul_of_nonneg_right ha hh]

theorem terminal_price_finish {g : ℝ} (hg : 0 < g) (n : ℕ) (ε B₀ : ℝ) :
    ∀ᶠ A in atTop, ∀ {N H S : ℝ}, 1 ≤ N → N ≤ A → 0 ≤ H → 0 < S → S ≤ 1 →
      (((2*n:ℕ):ℝ)+1)*((B₀*A^10*(A^(panelPower n))^5*(Real.exp (ε*N^((η₁)/2))*H)
          + H + Real.exp (2*g*A)*H)/S^3) + H ≤ Real.exp (4*g*A)*H/S^3 := by
  let V := (((2*n:ℕ):ℝ)+1)
  filter_upwards [terminal_exp_poly (4*(V+1)) 0 (show 0 < 2*g by positivity),
    terminal_amplify (show 0 < 4*g by positivity) ε (4*V*B₀) (10+panelPower n*5)]
    with A ha hu N H S hn hr hh hs hs'
  have hy : 1 ≤ Real.exp (2*g*A) := Real.one_le_exp_iff.mpr
    (mul_nonneg (by positivity) (zero_le_one.trans (hn.trans hr)))
  rw [pow_zero,mul_one] at ha
  have hx := mul_le_mul_of_nonneg_right ha (mul_nonneg (Real.exp_pos (2*g*A)).le hh)
  rw [←mul_assoc (Real.exp _),←Real.exp_add,show 2*g*A+2*g*A=4*g*A by ring] at hx
  have ht := hu hn hr hh
  rw [pow_add _ 10,pow_mul] at ht
  have hv : V*H ≤ V*(Real.exp (2*g*A)*H) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hh hy) (by unfold V; positivity)
  have he := (mul_le_of_le_one_right hh (pow_le_one₀ hs.le hs' (n:=3))).trans
    (le_mul_of_one_le_left hh hy)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  unfold V at hx hv ht
  linarith only [ht,hx,hv,he,mul_nonneg (Real.exp_pos (2*g*A)).le hh,mul_nonneg (Real.exp_pos (4*g*A)).le hh]

end

section
local notation "η₁" => (1/100000000 : ℝ)

variable {D ε : ℝ} {n o : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_depth (hd : CommonDecision h) (z : Z₀)
    (hu : Cloud.CompactPast s.grid (fun r => h.mask r z) o n (panelPower n) A) :
    Cloud.CompactPast s.grid (fun r => h.frozenMask r z) o n (thermalSpan n) A := by
  intro j hj hj' x
  obtain ⟨S,hS,he⟩ := hu j hj hj' x
  refine ⟨S,hS,fun l hl hh y hy hv => he l hl ?_ y hy ?_⟩
  · have h₀ : thermalSpan n ≤ panelPower n := by unfold thermalSpan panelPower;omega
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [s.large] : 1 ≤ A) h₀) (s.grid.pos _).le)
  · dsimp only
    rwa [hd.mask l (hl.trans hj')]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem heating_margin 
    (hstart : A^(thermalRange n)*s.grid.t 0 ≤ s.grid.t (l+1))
    (hR : s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (i+1)) :
    A^(thermalSpan n)*s.grid.t 0 ≤ s.grid.t (i+1) := by
  have ha := s.pos
  have hb := hstart.trans hR
  rw [thermalRange,pow_add,mul_assoc] at hb
  exact le_of_mul_le_mul_left hb (by positivity)

end

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

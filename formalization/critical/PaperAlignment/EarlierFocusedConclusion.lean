import FixedMass.Talenti
import PaperAlignment.EarlierFocusedTwins
import PaperAlignment.EarlierFocusedAllCosts

/-! Local comparison of every earlier insertion and simultaneous exact readout identities in physical variables. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedConclusionUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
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
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


set_option maxHeartbeats 6700000

theorem earlier_focused_conclusion (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100000000) {H₀ : ℝ} (hH₀ : 0 ≤ H₀) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup) {K u : ℝ},
      SensorSetup W φ m B K u → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      ∃ (a g : EarlierDrift) (G L C₀ C₁ : ℝ), 1 ≤ G ∧ 1 ≤ L ∧ 0 < C₀ ∧ 0 < C₁ ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (D₀ χ : ℝ), 1 ≤ D₀ ∧ 0 < χ ∧
      ∀ θ M Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n)
      ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
        (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
        Through (s.sample x₀) P (-β*A) (2*R) →
        ∃ D D' : Set (ℕ → Ω),
          MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H₀*A) ∧
          MeasurableSet D' ∧ (ν₀).real D' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
          ∀ (b : UnitTorus) {U : ℝ}, D₀*Real.exp y ≤ U → U ≤ A^2*Real.exp y →
          ∀ (p : PT) (x : UnitTorus), x ∈ ({p.1,p.2} : Set UnitTorus) → dist b x ≤ U/960 →
            d.FocusTwins e hk X Z n p x b U (earlierDecayFloor χ A (U/Real.exp y))
              (focusedPolynomial a g A n f * d.paperMajor X H k) G L C₀ C₁ D D' := by
  filter_upwards [earlier_focused_events W φ hβ hH₀,eventually_gt_atTop (0:ℝ)] with B hsel hb
  intro q m K u hs family hh hd
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨D₁,L',κ',γ',α',hD₁,hL',hκ',hγ',hα',hsel⟩ := hsel q m family hh hd
  let g : EarlierDrift := ⟨L',κ',γ',α',hL',hκ',hγ',hα'⟩
  obtain ⟨J₀,C₀,δ₀,L₀,κ₀,γ₀,hJ₀,hC₀,hδ₀,hL₀,hκ₀,hγ₀,ht⟩ :=
    Room.earlier_focused_bulk W φ m B family
  let a : EarlierDrift := ⟨L₀,κ₀,γ₀,1,hL₀,hκ₀,hγ₀,zero_lt_one⟩
  obtain ⟨D₂,K',C',δ,T,γ,hD₂,hK',hC',hδ,hT',hγ,hw⟩ :=
    Room.earlier_focused_columns W φ m B family
  obtain ⟨D₃,G,L,α,hD₃,hG,hL,hα,hp⟩ := hs.earlier_rate_physical hb family hT hh hd hβ
  obtain ⟨A₀,hA₀⟩ := eventually_atTop.1 (ht.and (hw.and (Room.focused_gate_upgrade hs)))
  refine ⟨a,g,G,L,C₀,max C' T,hG,hL,hC₀,hC'.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hp,eventually_gt_atTop (0:ℝ)] with R hp hR
  filter_upwards [hp] with J hp
  obtain ⟨n,hsel⟩ := hsel R J hR
  let D₀ := max D₁ (max D₂ (max D₃ (max (focusDivisor n) (8*(φ.radius+m.d.φ.radius)))))
  let χ := focusExponent γ g.α α δ g.κ n
  have hD₀ : 1 ≤ D₀ := (by linarith only [hD₁] : 1 ≤ D₁).trans (le_max_left _ _)
  refine ⟨n,D₀,χ,hD₀,focus_exponent_pos hγ g.hα hα hδ g.hκ n,?_⟩
  intro θ M Z hZ f
  filter_upwards [hsel θ M Z hZ,hp,
    earlier_focus_all_costs W φ m family hh B M θ Z n a g hZ hδ hδ₀,
    eventually_ge_atTop A₀,eventually_ge_atTop (10:ℝ),eventually_ge_atTop (1/J₀),
    eventually_ge_atTop ((1200:ℝ)^(2*n))] with N hf hp hcost hN hn hj hn'
  intro A C x₀ s d hr hx hrun
  obtain ⟨ht,hw,hg⟩ := hA₀ A (hN.trans d.fit.low)
  obtain ⟨D,hD,hP,hF⟩ := hf d hr hx hrun
  obtain ⟨D',F,hD',hP',hW⟩ := hp d hr hx hrun
  refine ⟨D,D',hD,hP,hD',hP',?_⟩
  intro k hk y hl hu hcut e X H hX b U hU hU₀ p x hxp hbx
  have he := (d.earlier_shot_horizon e hβ hk hl hu).2.2
  have hw₀ := (d.earlier_board_strength hx).1
  have ht₀ := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  have heq : Real.sqrt ((Real.exp y)^2) = Real.exp y := Real.sqrt_sq (Real.exp_pos _).le
  have h₀₁ := ((d.fit.site_le hr (Nat.zero_le k) hk.le).trans hl).trans_eq heq.symm
  have h₁ := d.tiny_padding hw₀ he le_rfl h₀₁ ht₀
  rw [heq] at h₁
  have hu₀ {v : ℝ} (h : v ≤ D₀) := (mul_le_mul_of_nonneg_right h (Real.exp_pos y).le).trans hU
  obtain ⟨hd₁,hd₂,hd₃,hd₄,hd₅⟩ :
      D₁ ≤ D₀ ∧ D₂ ≤ D₀ ∧ D₃ ≤ D₀ ∧ focusDivisor n ≤ D₀ ∧ 8*(φ.radius+m.d.φ.radius) ≤ D₀ := by
    have hill : max D₁ (max D₂ (max D₃
      (max (focusDivisor n) (8*(φ.radius+m.d.φ.radius))))) ≤ D₀ := le_rfl
    simp only [max_le_iff] at hill
    exact hill
  have h₃ : 3*(U/4) + m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace y) ≤ U := by
    linarith only [h₁,hu₀ hd₅]
  have hA := hn.trans d.fit.low
  have hJ' := (div_le_iff₀' hJ₀).mp ((hj.trans d.fit.low).trans (scale_floor hA).2)
  have hU₁ := ((one_mul (Real.exp y)).symm.le.trans (hu₀ hD₀))
  exact earlier_focus_twins (a:=a) (g:=g) p hxp hA (hn'.trans d.fit.low)
    hu hJ' (d.shot_between hk hl hu).2.2 hU₀ hbx hδ hδ₀ (zero_le_one.trans hG)
    (zero_le_one.trans hL) hγ hα (hu₀ hd₃) (hu₀ hd₄) (hW hk hl hu e) (hg d e)
    (hw d.room.self_of_nhds he (Real.exp_pos y) (by rw [←heq]; exact Real.sqrt_le_sqrt ht₀) (hu₀ hd₂) h₃)
    (ht d.room.self_of_nhds) (hF hk y hl hu hcut e X b (hu₀ hd₁))
    (hcost d hk hr hx hl hu hcut X e hX x b hU₁)

#print axioms earlier_focused_conclusion

end Board
end Gauge
end Critical.Shield.Method.Vary
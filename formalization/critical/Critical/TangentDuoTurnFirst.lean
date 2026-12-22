import Critical.TangentDuoTurnWalk

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnFirstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance turnFirstSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance turnFirstBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

variable {p' r : ℕ}
local notation "σ₀" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "τ" => s.startTime


def firstMark (j k : ℕ) (X : Column) :=
  b.earlierMark k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X)
    (s.flat_shot b.grid j)

theorem initial_current {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    (X : Column) (hp : p' ≠ 0)
    (hS : (b.corner j).S ≤ A^o*s.startTime) {D : ℝ} (hd : 0 ≤ D)
    (hb : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ D)
    (hT : Even.Capped μ p' (fun z => h.tangentJet (((level) j)) z
      (forward (r₀) w.2.1.2.1 X)) (D/s.startTime))
    (hU : Even.Capped μ p' (b.terminalValue k X (b.terminalWalk X k) (((level) j))) (D/s.startTime)) :
    Even.Capped μ p' (b.firstMark j k X) ((4/β^2 / (b.corner j).S)*(orbital s o *D)) := by
  let a := b.corner j
  let V := forward (r₀) w.2.1.2.1 X
  have hu : a.S ≤ 1 := b.corner_small j
  have hi := a.positive
  have h₁ := s.pos
  have h₂ := q.beta
  have h₃ := q.setup.bound
  have h₄ := s.startTime_pos
  let E := 8*(β+q.setup.potential*A^o+1)
  have he : 0 ≤ E*D := by unfold E; positivity
  have h₅ : 8*(β+q.setup.potential/s.startTime*a.S+1)*‖kinetic V.2.1‖ ≤ E*D := by
    refine mul_le_mul ?_ hb (norm_nonneg _) (by unfold E; positivity)
    have hh : q.setup.potential/s.startTime*a.S ≤ q.setup.potential*A^o :=
      (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ q.setup.potential/s.startTime)).trans_eq
        (by field_simp;ring)
    unfold E
    linarith only [hh]
  obtain ⟨Y,hY,hy⟩ := hT.sub hU hp
  have h₆ := (((Even.Bound.constant (le_of_eq (Real.norm_of_nonneg he))
    (μ:=ν₀)).mono_measure hμ).add (hY.scale a.S) hp).scale (4/β^2/a.S)
  rw [Real.norm_of_nonneg hi.le,Real.norm_of_nonneg (by positivity : 0 ≤ 4/β^2/a.S)] at h₆
  have h₇ : a.S*(D/s.startTime + D/s.startTime) ≤ 2*A^o*D := by
    refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_
    field_simp
    ring
  refine ⟨_,h₆.mono (mul_le_mul_of_nonneg_left (le_trans (add_le_add_left h₇ _)
    (le_of_eq ?_)) (by positivity)),?_⟩
  · unfold E orbital;ring
  filter_upwards [hy] with z hz
  change ‖b.firstMark j k X z‖ ≤ (4/β^2/a.S)*(E*D+a.S*Y z)
  let r := s.flat_shot b.grid j
  refine (Reading.short_sandwich a z hu (h.bounded r.bound (restore W z))
    V.2.1 (b.earlierJet k X V (Shot.factor A (r₀) w.2.1.2.1 X) ((level) j) z)).trans ?_
  have hs₀ (α : ℝ) (T : Op) : (α:ℂ) • T = α • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  unfold earlierJet Room.correctedJet
  rw [hs₀]
  exact mul_le_mul_of_nonneg_left (add_le_add h₅ (mul_le_mul_of_nonneg_left hz hi.le))
    (by positivity)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem initial_orbit (s : Gauge W φ m B A) (hq : q.setup.potential ≤ A) (o : ℕ) :
    orbital s o ≤ A^(2+o) := by
  have ha := s.large
  have hp := s.pos
  have hv : 1 ≤ A^o := one_le_pow₀ (by linarith only [ha])
  have h₂ : β ≤ 1 := by linarith only [q.short]
  have h₃ : β+q.setup.potential*A^o+1 ≤ (A+2)*A^o := by
    linarith only [mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ A^o),h₂,hv]
  rw [pow_add,orbital]
  nlinarith only [h₃,mul_le_mul_of_nonneg_right
    (show 8*(A+2)+2 ≤ A^2 by nlinarith only [ha]) (by positivity : 0 ≤ A^o)]

variable {d₁ : ℕ}

theorem initial_report {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    (X : Column)
    (hS : (b.corner j).S ≤ A^o*s.startTime) (hd : 0 ≤ H)
    (hR : Reading.report_bound.choose ≤ A) (hβ : 3*(4/β^2) ≤ A) (hq : q.setup.potential ≤ A)
    (hb : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ A^d₁*H)
    (hT : Even.Capped μ 256 (fun z => h.tangentJet ((level) j) z
      (forward (r₀) w.2.1.2.1 X)) (A^d₁*H/s.startTime))
    (hU : Even.Capped μ 256 (b.terminalValue k X (b.terminalWalk X k) ((level) j)) (A^d₁*H/s.startTime))
    (p : Ends) :
    Even.Capped μ 256 (fun z => Reading.report (b.corner j).positive (b.firstMark j k X z) p)
      (A^(4+o+d₁)*H) := by
  have ha := s.pos
  have ht := (b.corner j).positive
  have hβ' := q.beta
  have hu : (b.corner j).S ≤ 1 := b.corner_small j
  have hY := b.initial_current hμ X (by decide : (256:ℕ) ≠ 0) hS (by positivity) hb hT hU
  have hc := Reading.report_bound.choose_spec.1
  refine Even.Capped.mono (hY.weighted (mul_nonneg hc ht.le) ?_) ?_
  · exact .of_forall fun z => Reading.report_bound.choose_spec.2 ht hu _ _
  have hv : 4/β^2 ≤ A := by linarith only [hβ,ha]
  have hw := orbital_nn s o
  rw [←mul_assoc (Reading.report_bound.choose * _),show
    Reading.report_bound.choose * (b.corner j).S * (4/β^2 / (b.corner j).S) =
    Reading.report_bound.choose * (4/β^2) by field_simp;ring]
  refine (mul_le_mul (mul_le_mul hR hv (by positivity) ha.le)
    (mul_le_mul_of_nonneg_right (initial_orbit s hq o) (by positivity)) (by positivity)
    (by positivity)).trans_eq ?_
  simp only [pow_add]
  ring

theorem initial_entry_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B)
    (hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), m.Localized ρ 1 K)
    (o : ℕ) {θ : ℝ} (hθ : 0 < θ) (hu : θ ≤ 1/50000) (hβ : β ≤ 1/100000000) :
    ∃ D : ℕ,
    ∀ᶠ A in atTop, ∀ {D₀ : ℝ} {s : Gauge W φ m B A} {w : Input}
    {h : s.Room w} (b : FlatBoard h θ D₀), A ≤ -w.1 → |D₀| ≤ A →
    (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) →
    ‖w.2.1.2.1‖ ≤ 1 → ∀ {X : Column} {H : ℝ}, 0 ≤ H →
      ‖forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (7*A)*H →
      shortSize s (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) ≤ A^9*H →
      ∀ j < b.grid.part.count,
        (∀ i ≤ j, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|) →
        s.grid.t (s.grid.firstFace (b.grid.atTime (j+1))+1) ≤ A^o*s.grid.t 0 →
        ∀ k ≤ j+1, ∀ p : Ends, Even.Capped
          ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (j+1))))) 256
          (fun z => Reading.report (b.corner k).positive (b.firstMark k (j+1) X z) p) (A^D*H) := by
  obtain ⟨r,hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  obtain ⟨t,ht⟩ := prefix_polynomial (W:=W) (φ:=φ) q m
  let n := layers θ o + 1
  let a₀ := o*r+5+9
  let b₀ := o*t+1
  let d₀ := (b₀+38+o+1)*n+a₀
  refine ⟨4+o+d₀,?_⟩
  filter_upwards [terminal_probes (W:=W) (φ:=φ) (B:=B) m hp,Room.width_variable W φ m hB,
    packed_scale W φ m hB, eventually_ge_atTop (responseRate m), eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop (2*m.d.φ.radius),
    (Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop 1), eventually_ge_atTop Reading.report_bound.choose,
    eventually_ge_atTop (3*(4/β^2)), eventually_ge_atTop q.setup.potential,
    Even.choose_order, Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4*basisCharge))]
      with A hm hw hpu hR hφ hψ hθ' h₂ h₃ h₄ hord h₆
  obtain ⟨p,hn',hpa,h₅,h₇⟩ := hord
  intro D₀ s w h b hP h₁ hs hgu X H hh hv hX j hj hc hV₀ k hk pt
  have hL : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP
  have hA := s.pos
  have hY : 4*basisCharge * ‖forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (24*A)*(A^9*H) := by
    refine (mul_le_mul h₆ hv (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hA]))
      (le_mul_of_one_le_left hh (one_le_pow₀ (by linarith only [s.large]))) hh
      (Real.exp_pos _).le
  let l := s.grid.firstFace (b.grid.atTime k)
  obtain ⟨l₀,hl,hlend,_⟩ := b.turn_last_face hj hu hθ'
  have htend := b.panel_bound hβ (j+1)
  have hV : s.grid.t (l₀+1) ≤ A^o*s.grid.t 0 :=
    (s.grid.increasing (show l₀+1 ≤ s.grid.firstFace (b.grid.atTime (j+1))+1 by
      exact hlend.le.trans (Nat.le_succ _)) htend).trans hV₀
  have hT := b.panel_begin_depth hj hl hV
  have hf (i : ℕ) (hi : i ≤ j) := b.panel_earlier hl hV hi
  have he (i : ℕ) (hi : i ≤ j) : s.grid.firstFace (b.grid.atTime i) ≤ s.grid.firstFace (-β*A) := by
    have hz := b.terminal_levels (hi.trans hj.le)
    change s.grid.firstFace (b.grid.atTime i) ≤
      s.grid.firstFace (b.grid.atTime b.grid.part.count) at hz
    rwa [b.grid.last] at hz
  have he' : l < s.grid.k := b.panel_bound hβ k
  have hcut : s.grid.t (l+1) ≤ A^o*s.grid.t 0 :=
    (s.grid.increasing (Nat.succ_le_succ (b.terminal_levels hk)) htend).trans hV₀
  have width := hw (by omega : 0 < 2*p) hpa h b.room hL
  have hq := b.panel_linear_walk (j:=j) hP hφ hψ hθ' (fun i hi => hc i (Nat.le_of_lt_succ hi))
    (fun u hu => hpu h hP hu _) (fun i hi => hs _ (he i hi)) hgu (hm s)
    ((by decide : 128 ≤ 256).trans hn') width hX hY
    (fun i hi => hr (hf i hi).1 (hf i hi).2.1) (fun i hi => (hf i hi).2.2)
    (fun i hi => ht (hf i hi).1 (hf i hi).2.1 hR)
    le_rfl he'.le (ht he' hcut hR)
  have hu := linear_growth s (row_growth s b.grid.fit.positive.le le_rfl h₁ h₂ h₃ h₄ o) h₅ b₀
  have hz : (1+linearTransfer s D₀ A p o b₀)^(j+1+1)*A^a₀ ≤ A^d₀ := by
    unfold d₀
    rw [pow_add _ _ a₀,pow_mul _ _ n]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (pow_le_pow_right₀ (le_add_of_nonneg_right
      (linearTransfer_nn s D₀ A p o b₀)) (by unfold n;omega : j+1+1 ≤ n)).trans ?_
    have hnn := linearTransfer_nn s D₀ A p o b₀
    refine pow_le_pow_left₀ (by positivity) (hu.trans ?_) n
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left h₇ (by positivity)
  have hx : A^(o*r+5)*(A^9*H) ≤ A^d₀*H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz hh)
    rw [show a₀ = o*r+5+9 from rfl, pow_add _ (o*r+5)]
    have hh' := one_le_pow₀ (n:=j+1+1) (le_add_of_nonneg_right (linearTransfer_nn s D₀ A p o b₀))
    exact le_trans (le_mul_of_one_le_left (by positivity) hh') (le_of_eq (by ring))
  have hb₀ : Even.Capped ν₀ 256
      (b.terminalValue (j+1) X (b.terminalWalk X (j+1)) l) (A^d₀*H/s.startTime) := by
    obtain ⟨Y,hY',hY''⟩ := hq
    refine Even.Capped.mono ⟨Y,hY'.limit hn',hY''⟩ ?_
    apply div_le_div_of_nonneg_right _ s.startTime_pos.le
    unfold a₀ at hz
    rw [pow_add _ (o*r+5)] at hz
    simpa only [mul_assoc,b₀] using mul_le_mul_of_nonneg_right hz hh
  have hW := b.panel_tangent he'.le hgu (hm s) (width.limit hn') _ hX hY (hr he' hcut)
  have hμ : ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (j+1))))) ≤
      ((ν₀).restrict (h.safe l)) :=
    Measure.restrict_mono (Shot.later_safe h (b.terminal_levels hk)) le_rfl
  have hS : (b.corner k).S ≤ A^o*s.startTime := by
    have hu := h.shot_after he' (s.flat_shot b.grid k).arc
    exact (hu.trans hcut).trans_eq (congrArg (fun t => A^o*t) s.grid.start)
  have hk₀ : ‖kinetic (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X).2.1‖ ≤ A^d₀*H := by
    refine le_trans ?_ (hX.trans ((le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith only [s.large]))).trans hx))
    have hτ := s.startTime_pos
    exact le_add_of_nonneg_left (by positivity)
  exact b.initial_report Measure.restrict_le_self X hS hh h₂ h₃ h₄ hk₀
    ((hW.1.mono (div_le_div_of_nonneg_right hx s.startTime_pos.le)).mono_measure hμ)
    (hb₀.mono_measure Measure.restrict_le_self) pt

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

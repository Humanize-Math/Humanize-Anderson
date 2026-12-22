import Critical.TangentDuoPlatePulse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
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
local instance plateReadSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateReadBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}

local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)

local notation "η₁" => (1/100000000 : ℝ)
open Tangent.Match

variable {f r d : ℕ} {u₀ χ : ℝ} {E : Set (ℕ → Ω)}

local notation "j₁" => (level) (j+1)
local notation "k₀" => b.panelIndex j i
local notation "trial₁" => s.full_trial
local notation "γ₀" => 2*historyExponent m+60

theorem plate_close
    (hd : DecisionJets W φ m B) (hw : A ≤ -w.1)
    (hj : (j₁) < s.grid.k) (hl : l ∈ b.faces j)
    (hi : i < l) (hu : i+1 < s.grid.k)
    (hf : 60 ≤ f) (ht : A^f*s.grid.t (i+1) ≤ s.grid.t (l+1))
    (hA : 20000000 ≤ A) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ (r₁)) (hm : m.d.φ.radius ≤ (r₁)) (ha : m.dependency ≤ A)
    (hV : b.EarlierSize (k₀) X v a H (γ₀)) (hH : 0 < H)
    (hh : SlotSize (h.contact ((trial₁) hu).bound ((trial₁) hu).arc)
      (A^3*Real.exp (s.grid.logPoint (i+1))) (Real.exp A^21) γ)
    (hdec : 2*(4096*(Real.exp A^21)^11*Real.sqrt γ)*
      Real.exp ((2*historyExponent m + 61 + 3)*A) ≤ Real.exp (-40*A))
    (p : Ends) (x : UnitTorus) (hxy : dist p.2 x ≤ sensorRadius s l / 10) :
    let q := (trial₁) hu
    let V := b.earlierMark (k₀) X v a q
    Capped ((twins W (Metric.closedBall x (sensorRadius s l))).restrict
      (h.safe (j₁) ×ˢ h.safe (j₁))) 128
      (fun z => Reading.report (h.contact q.bound q.arc).positive (V z.1) p -
        Reading.report (h.contact q.bound q.arc).positive (V z.2) p) (Real.exp (-40*A)*H) := by
  intro u V
  have he : Real.exp (s.grid.logPoint (i+1)) = (t₀) := by
    rw [Mesh.logPoint,min_eq_left hu.le,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
  obtain ⟨m₀,t₁,hm₀,ht₁,hi',hk,hj',hu'⟩ := b.panel_anchor hj hl hi hu hB
  have ht' : s.grid.firstFace (s.grid.logPoint (i+1)) ≤ m₀ := by rwa [s.first_full hu]
  obtain ⟨h₁,h₂⟩ := panel_twin_margin hA hθ' hf ht hu'
  rw [←he] at h₂
  have hc := b.terminal_double hd u ht' hm₀ ht₁ hw hk hθ hφ hm ha h₁ h₂ hV hH x p hxy hh
  have hsafe := Shot.later_safe h hj'
  refine Capped.mono (hc.mono_measure (Measure.restrict_mono
    (Set.prod_mono hsafe hsafe) le_rfl)) ?_
  have hK : ‖Trajectory.Body.kinetic v.2.1‖ ≤ Real.exp ((γ₀)*A)*H :=
    le_trans ((norm_snd_le v.2.1.2).trans
      ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))) hV.1
  have hp := s.pos
  have hL : 0 ≤ (γ₀) := by linarith only [historyExponent_nonneg m]
  have hU : H ≤ Real.exp ((γ₀)*A)*H :=
    le_mul_of_one_le_left hH.le (Real.one_le_exp_iff.mpr (mul_nonneg hL hp.le))
  have hs₀ : 3 ≤ Real.exp (4*A) := by linarith only [hA,Real.add_one_le_exp (4*A)]
  have hs := mul_le_mul_of_nonneg_right hs₀ (by positivity : 0 ≤ Real.exp ((γ₀)*A)*H)
  rw [←mul_assoc (Real.exp (4*A)),←Real.exp_add,
    show 4*A + (γ₀)*A = (2*historyExponent m + 61 + 3)*A by ring] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hdec hH.le)
  linarith only [mul_le_mul_of_nonneg_left (show H + ‖Trajectory.Body.kinetic v.2.1‖ +
      4*(Real.exp ((γ₀)*A)*H) ≤ 2*(Real.exp ((2*historyExponent m + 61 + 3)*A)*H) by
        linarith only [hs,hK,hU]) (show 0 ≤ 4096*(Real.exp A^21)^11*Real.sqrt γ by positivity)]

/-- A single earlier observation, together with all its resampled
copies. The driving size a is positive even for a small direction. -/
theorem plate_view (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hd : DecisionJets W φ m B) (hβ : β ≤ 1/100000000)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (c : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {D₀ : ℝ} (b : FlatBoard h θ D₀),
      A ≤ -w.1 → ∀ {H a : ℝ} {v : Input} {X : Column} {j l i r f : ℕ},
      l ∈ b.faces j → i < l → ∀ hi : i+1 < s.grid.k,
      60 ≤ f → A^f*s.grid.t (i+1) ≤ s.grid.t (l+1) →
      let S := h.safe (s.grid.firstFace (b.grid.atTime (j+1)))
      let k := b.panelIndex j i
      let q₁ := s.full_trial hi
      let T := b.earlierMark k X v a q₁
      let Y := h.contact q₁.bound q₁.arc
      0 < a → b.EarlierSize k X v a (Real.exp A*a) (2*historyExponent m+60) →
      b.PanelWide k X v a (Real.exp A*a) c →
      (∀ p : Ends, Capped ((ν₀).restrict S) 128
        (fun z => Reading.report Y.positive (T z) p) (A^r*H)) →
      Nonempty (PlatePulse.View P Y T S a (A^r*H/a) (Real.exp ((c+14)*A))) ∧
        PlatePulse.Close W Y T S a (sensorRadius s l) (Real.exp (-39*A)) := by

  obtain ⟨γ,hγ,hy⟩ := Room.scheduled_slot q Ω
  have hc : 61 ≤ 2*historyExponent m+61 := by linarith only [historyExponent_nonneg m]
  have hw := tendsto_rpow_atTop (show 0 < θ/2 by positivity)
  filter_upwards [hy,Board.proxy_decay hc hγ,Board.switch_ready W φ m B,account W φ m B,
    eventually_ge_atTop (20000000:ℝ),
    hw.eventually (eventually_ge_atTop (2*φ.radius)),
    hw.eventually (eventually_ge_atTop m.d.φ.radius),
    eventually_ge_atTop m.dependency,eventually_ge_atTop (Real.exp 2*(8*(2+1+B+1))),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))]
    with A hslot hdec hswitch hacc hA hφ hm hdep hB hreport
  intro s w h D₀ b hw H a v X j l i r f hl hi hi' hf ht S k q₁ T Y ha hV hwide hlow
  have hj := b.panel_bound hβ (j+1)
  have he : Real.exp (s.grid.logPoint (i+1)) = Real.sqrt (s.grid.t (i+1)) := by
    rw [Mesh.logPoint,min_eq_left hi'.le,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
  have hh := hslot h q₁.bound q₁.arc (hswitch s) (by
    rw [he]
    exact slot_mini (by linarith only [hA]) ((Finset.mem_Ico.mp hl).2.trans hj) hf ht)

  have hv : 0 < Real.exp A * a := by positivity
  have heq : s.grid.firstFace (s.grid.logPoint (i+1)) ≤ s.grid.firstFace (b.grid.atTime (j+1)) := by
    rw [s.first_full hi']
    exact (hi.trans (Finset.mem_Ico.mp hl).2).le
  constructor
  · have hM := (b.earlier_measured k X v a q₁).mono_measure
      (Measure.restrict_mono (Shot.later_safe h heq) le_rfl)
    apply PlatePulse.view ha (h.safe_meas hj.le) hM
    · intro p
      rw [div_mul_cancel₀ _ ha.ne']
      exact hlow p
    intro p
    apply (PanelWide.row b hwide q₁ p (hacc s) hreport hv.le).mono
    rw [←mul_assoc,←Real.exp_add]
    exact le_of_eq (by ring_nf)
  intro p x hx
  have ha₁ := b.plate_close hd hw hj hl hi hi' hf ht hA hθ hθ'
    (hB.trans (by nlinarith only [hA])) hφ hm hdep hV hv hh hdec p x hx
  apply ha₁.mono
  rw [←mul_assoc,←Real.exp_add]
  exact le_of_eq (by ring_nf)

end FlatBoard

namespace PlatePulse
open Tangent.Match TwoLoop.Return.Difference Shot.Backheat Room Even Even.Pieces Board
open scoped ENNReal
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable [StandardBorelSpace Ω]
variable {b : Contact (ℕ → Ω) β} {T : (ℕ → Ω) → Op} {S : Set (ℕ → Ω)}
  {σ a₁ a₂ ρ r κ ε c : ℝ} {w₀ : ℕ}

omit [StandardBorelSpace Ω] in
theorem density_volume (hA : 16 ≤ A) {t : ℝ}
    (ht : 0 < t) (hrel : r^2 ≤ A^w₀*t) :
    (2*(A^2*r))^4/t^2 ≤ A^(2*w₀+9) ∧ (2*A^30+5)^4 ≤ A^124 := by
  have ha : 1 ≤ A := by linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ = 16 * A^8 * (r^2)^2 := by ring
      _ ≤ A * A^8 * (A^w₀*t)^2 := mul_le_mul (mul_le_mul_of_nonneg_right hA
        (by positivity)) (pow_le_pow_left₀ (sq_nonneg _) hrel 2) (sq_nonneg _) (by positivity)
      _ = _ := by rw [pow_add,mul_pow,←pow_mul,Nat.mul_comm w₀]; ring
  have hu : 2*A^30+5 ≤ A^31 := by
    rw [show A^31 = A^30*A by ring]
    linarith only [one_le_pow₀ (n:=30) ha,
      mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ A^30)]
  exact (pow_le_pow_left₀ (by positivity) hu 4).trans_eq (by rw [←pow_mul])

omit [StandardBorelSpace Ω] in
theorem density_cost_limit (c : ℝ) (w₀ : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ A in atTop, A^(2*w₀+133) ≤ Real.exp A ∧
      ∀ V t : ℝ, 0 ≤ V → V ≤ A^(2*w₀+9) → 1/t^2 ≤ Real.exp (12*A) →
      V*(Real.exp (-39*A)+4*Real.exp ((c+14)*A)*Real.exp (-((c+64)*A)))+
        Real.exp (-(2*κ/3)*A^2)*Real.exp ((c+14)*A)/t^2 ≤ Real.exp (-35*A) := by
  filter_upwards [eventually_ge_atTop (16:ℝ),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2*w₀+133):ℝ) 1
      (by norm_num)).eventually (ge_mem_nhds zero_lt_one),
    eventually_ge_atTop ((c+64)/(2*κ/3))] with A ha hu ht
  rw [Real.rpow_natCast,neg_one_mul,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at hu
  refine ⟨hu,?_⟩
  intro V t hv hV hb
  have h₀ : V ≤ Real.exp A :=
    hV.trans ((pow_le_pow_right₀ (show 1 ≤ A by linarith) (show 2*w₀+9 ≤ 2*w₀+133 by omega)).trans hu)
  have he : Real.exp ((c+14)*A)*Real.exp (-((c+64)*A)) ≤ Real.exp (-39*A) := by
    rw [←Real.exp_add,Real.exp_le_exp]; linarith
  have he' : Real.exp (-(2*κ/3)*A^2)*Real.exp ((c+14)*A)/t^2 ≤ Real.exp (-38*A) := by
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    have hl := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (show 0 < 2*κ/3 by positivity)).mp ht) (show 0 ≤ A by linarith)
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith only [hl]
  rw [mul_assoc (4:ℝ)]
  have he₁ := mul_le_mul h₀
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)))
    (by positivity : 0 ≤ Real.exp (-39*A)+4*(Real.exp ((c+14)*A)*Real.exp (-((c+64)*A)))) (Real.exp_pos _).le
  refine (add_le_add he₁ he').trans ?_
  rw [show -35*A = 3*A + -38*A by ring,Real.exp_add]
  have hh : Real.exp A * Real.exp (-39*A) = Real.exp (-38*A) := by
    rw [←Real.exp_add]; congr 1; ring
  have ht' : 6 ≤ Real.exp (3*A) := by linarith only [ha,Real.add_one_le_exp (3*A)]
  linarith only [hh,mul_le_mul_of_nonneg_right ht' (Real.exp_pos (-38*A)).le]

theorem View.localized_density
    (hp : View P b T S σ a₁ (Real.exp ((c+14)*A)))
    (h : Close W b T S σ ρ (Real.exp (-39*A))) (hσ : 0 < σ) (hm : MeasurableSet S)
    (hρ : 0 < ρ) (hr : ρ/4 ≤ 1) (hs : (ν₀).real Sᶜ ≤ Real.exp (-256*((c+64)*A)))
    (x : UnitTorus) (hr' : 0 < r) (hκ : 0 < κ)
    (ha : 16 ≤ A) (hv : A^2*r ≤ A^30*((2/5*ρ)/4)) (hrel : r^2 ≤ A^w₀*b.S)
    (hb : 1/b.S^2 ≤ Real.exp (12*A))
    (h₁ : A^(2*w₀+133) ≤ Real.exp A)
    (h₂ : ∀ V t : ℝ, 0 ≤ V → V ≤ A^(2*w₀+9) → 1/t^2 ≤ Real.exp (12*A) →
      V*(Real.exp (-39*A)+4*Real.exp ((c+14)*A)*Real.exp (-((c+64)*A)))+
        Real.exp (-(2*κ/3)*A^2)*Real.exp ((c+14)*A)/t^2 ≤ Real.exp (-35*A)) :
    Allowance W ρ 128 (hp.density x r κ)
      (A^(2*w₀+133) * a₁) (Real.exp ((c+15)*A)) 0 (Real.exp (-35*A)) := by
  have hA : 0 < A := by linarith
  obtain ⟨hV,hU⟩ := density_volume ha b.positive hrel
  have ha₁ := (hp.low (0,0)).pos
  have hc : (2*A^30+5)^4 * ((2*(A^2*r))^4/b.S^2) ≤ A^(2*w₀+133) :=
    (mul_le_mul hU hV (by positivity) (by positivity)).trans_eq (by
      rw [←pow_add];congr 1;omega)
  refine (hp.density_cost h hσ hm hρ hr hs (Real.exp_pos _).le x (by positivity)
    hr' hκ (by positivity) hv).mono ?_ ?_ le_rfl (h₂ _ _ (by positivity) hV hb)
  · rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hc ha₁
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hc.trans h₁) (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add];congr 1;ring

end PlatePulse
end Gauge
end Critical.Shield.Method.Vary


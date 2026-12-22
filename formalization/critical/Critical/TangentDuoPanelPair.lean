import Critical.TangentDuoPanelBridge
import Critical.TangentSlotTwinEntry
import Critical.TangentSlotProximity
import Critical.SpatialRestartMacroRead
import Critical.TangentSlotBill
import Critical.AnnulusEvenExcess
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open MeasureTheory Filter Set
set_option maxHeartbeats 240000

variable {α : Type} [m₀ : MeasurableSpace α] {μ : Measure α}
  {ν : Measure (α × α)} [IsProbabilityMeasure ν]
  {E : Set α} {Y T : α → ℝ} {a b c d : ℝ}


theorem coupled_bound (h₁ : MeasurePreserving Prod.fst ν μ)
    (h₂ : MeasurePreserving Prod.snd ν μ)
    (ha : Bound μ 256 Y a) (hS : MeasurableSet E)
    (hd : μ.real Eᶜ ≤ Real.exp (-256*d))
    (h : Capped (ν.restrict (E ×ˢ E)) 128 (fun z => Y z.1 - Y z.2) c) :
    Bound ν 128 (fun z => Y z.1-Y z.2) (c+4*a*Real.exp (-d)) := by
  let G := fun z : α × α => Y z.1 - Y z.2
  have hg : Bound ν 256 G (a+a) :=
    (ha.lift _ h₁).sub (ha.lift _ h₂) (by decide)
  have he {f : α × α → α} (hf : MeasurePreserving f ν μ) :
      Bound ν 128 (fun z => ‖(f ⁻¹' Eᶜ).indicator G z‖) ((a+a)*Real.exp (-d)) :=
    ((hg.short (f ⁻¹' Eᶜ) ((hf.measureReal_preimage hS.compl.nullMeasurableSet).trans_le hd)).indicator
      (hf.measurable hS.compl)).norm
  have ht := ((h.bound (hg.measured.mono_measure Measure.restrict_le_self)).indicator
    (hS.prod hS)).norm
  have hh := ht.add ((he h₁).add (he h₂) (by decide)) (by decide)
  refine (hh.major hg.measured ?_).mono (by ring_nf;exact le_rfl)
  filter_upwards with z
  change ‖G z‖ ≤ ‖‖(E ×ˢ E).indicator G z‖ +
    (‖(Prod.fst ⁻¹' Eᶜ).indicator G z‖ + ‖(Prod.snd ⁻¹' Eᶜ).indicator G z‖)‖
  conv_rhs => rw [Real.norm_of_nonneg (by positivity)]
  by_cases h₁' : z.1 ∈ E
  · by_cases h₂' : z.2 ∈ E
    · rw [indicator_of_mem (show z ∈ E ×ˢ E from ⟨h₁',h₂'⟩)]
      exact le_add_of_nonneg_right (by positivity)
    rw [indicator_of_mem (show z ∈ Prod.snd ⁻¹' Eᶜ from h₂')]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_left (norm_nonneg _))
  rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Eᶜ from h₁')]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_left (norm_nonneg _))

end Critical.Tangent.Even.Pieces.Twin
end

noncomputable section
namespace Critical.Tangent.Even.Pieces
open MeasureTheory Filter Set PAM4D FixedMass ProbabilityTheory
open scoped ENNReal FixedMass
open Critical.Shield.Alarm.OffBall
local instance panelTwinUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω} [StandardBorelSpace Ω]
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {a b d c ρ : ℝ} {Y : (ℕ → Ω) → ℝ} {S : Set (ℕ → Ω)}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem coupled_bill {x : UnitTorus} (hS : MeasurableSet S)
    (hd : (ν₀).real Sᶜ ≤ Real.exp (-256*d))
    (hm : AEStronglyMeasurable Y ((ν₀).restrict S))
    (ha : Capped ((ν₀).restrict S) 128 Y a)
    (hb : Capped ν₀ 256 Y b)
    (h : Capped ((twins W (Metric.closedBall x ρ)).restrict (S ×ˢ S)) 128
      (fun z => Y z.1-Y z.2) c) :
    Pieces W ρ 128 (S.indicator Y) a b (2*(c+4*b*Real.exp (-d))) := by
  let U := (rawInfo W (Metric.closedBall x ρ)).le
  have ha' := (ha.bound hm).indicator hS
  have hb' := ((hb.mono_measure Measure.restrict_le_self).bound hm).indicator hS
  have hc : Capped ((twins W (Metric.closedBall x ρ)).restrict (S ×ˢ S)) 128
      (fun z => S.indicator Y z.1 - S.indicator Y z.2) c := by
    obtain ⟨Z,hZ,hz⟩ := h
    refine ⟨Z,hZ,?_⟩
    filter_upwards [hz,ae_restrict_mem (hS.prod hS)] with z hz ht
    rw [indicator_of_mem ht.1,indicator_of_mem ht.2]
    exact hz
  have hw := Twin.coupled_bound (Twin.first ν₀ U) (Twin.second ν₀ U) hb' hS hd hc
  have hh := local_bill (W:=W) (x:=x) ha' hb' hw
  unfold Bill at hh
  simp only [one_mul] at hh
  rw [two_mul]
  exact hh.pieces (by decide)

/-- The measured local value can be used pointwise on any smaller safe set. -/
theorem coupled_data {x : UnitTorus} {V : (ℕ → Ω) → ℂ}
    (hS : MeasurableSet S) (hd : (ν₀).real Sᶜ ≤ Real.exp (-256*d))
    (hm : AEStronglyMeasurable V ((ν₀).restrict S))
    (ha : Capped ((ν₀).restrict S) 128 V a)
    (hb : Capped ν₀ 256 V b)
    (h : Capped ((twins W (Metric.closedBall x ρ)).restrict (S ×ˢ S)) 128
      (fun z => V z.1-V z.2) c) :
    ∃ F, Measurable F ∧ Pieces W ρ 128 F a b (2*(c+4*b*Real.exp (-d))) ∧
      ∀ᵐ z ∂(ν₀).restrict S, ‖V z‖ ≤ F z := by
  let Y z := ‖V z‖
  have ha' : Capped ((ν₀).restrict S) 128 Y a := by
    obtain ⟨Z,hZ,hz⟩ := ha
    exact ⟨Z,hZ,hz.mono fun z hz => by simpa only [Y,norm_norm] using hz⟩
  have hb' : Capped ν₀ 256 Y b := by
    obtain ⟨Z,hZ,hz⟩ := hb
    exact ⟨Z,hZ,hz.mono fun z hz => by simpa only [Y,norm_norm] using hz⟩
  have hp := coupled_bill (Y:=Y) (W:=W) (x:=x) (ρ:=ρ) hS hd hm.norm ha' hb' (c:=c) (by
    obtain ⟨Z,hZ,hz⟩ := h
    exact ⟨Z,hZ,hz.mono fun z hz => (show ‖Y z.1-Y z.2‖ ≤ ‖V z.1 - V z.2‖ by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _).trans hz⟩)
  have hy : AEStronglyMeasurable (S.indicator Y) ν₀ := ((ha'.bound hm.norm).indicator hS).measured
  refine ⟨hy.mk _,hy.stronglyMeasurable_mk.measurable,hp.major ?_,?_⟩
  · filter_upwards [hy.ae_eq_mk] with z hz
    exact le_of_eq (congrArg norm hz.symm)
  filter_upwards [ae_restrict_of_ae hy.ae_eq_mk,ae_restrict_mem hS] with z hz hs
  rw [←hz,indicator_of_mem hs]

end Critical.Tangent.Even.Pieces
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance panelEntryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance panelEntrySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance panelEntryBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



theorem PanelWide.row (hs : b.PanelWide k X v a H c)
    (r : s.Shot y) (x : Ends)
    (hc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hH : 0 ≤ H) :
    Capped ν₀ 256 (fun z => Reading.report (h.contact r.bound r.arc).positive
      (b.earlierMark k X v a r z) x) (Real.exp ((c+13)*A)*H) := by
  let T := h.contact r.bound r.arc
  have hp := s.pos
  have h₄ : 4 ≤ A := by linarith only [s.large]
  have hK : 0 ≤ kineticCost s := kineticCost_nn s
  have hu : T.S ≤ 1 := h.observation_time r.bound r.arc
  have hS := T.positive
  have hc' := Reading.report_bound.choose_spec.1
  have hβ := q.beta
  obtain ⟨Z,hZ,hz⟩ := hs.2 _ r.bound
  have hv : ‖Trajectory.Body.kinetic v.2.1‖ ≤ Real.exp (c*A)*H :=
    le_trans ((norm_snd_le v.2.1.2).trans
      ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))) hs.1
  have hconst := Bound.constant (p:=256) (μ:=ν₀) (x:=‖Trajectory.Body.kinetic v.2.1‖)
    ((Real.norm_of_nonneg (norm_nonneg _)).le.trans hv)
  have hg := hconst.add hZ.norm (by decide)
  have hk : kineticCost s + 1 ≤ Real.exp ((10+1)*A) :=
    (add_le_add le_rfl (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 10*A))).trans
      (bill_price hc le_rfl)
  have h₃ : 3 ≤ Real.exp A := by linarith only [h₄,Real.add_one_le_exp A]
  let L := Reading.report_bound.choose * (4/β^2) * (kineticCost s + 1)
  have hL : 0 ≤ L := by unfold L; positivity
  refine (hg.capped.weighted hL ?_).mono ?_
  · filter_upwards [hz] with z hz
    refine (Reading.report_bound.choose_spec.2 hS hu _ x).trans ?_
    have hb := Reading.sandwich_budget T z hu (h.bounded r.bound (restore W z))
      v.2.1 (b.earlierJet k X v a (head₁) z)
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    unfold L
    rw [←mul_assoc, show Reading.report_bound.choose*T.S*(4/β^2/T.S) =
        Reading.report_bound.choose*(4/β^2) by field_simp; ring,
      mul_assoc (Reading.report_bound.choose*(4/β^2)) (kineticCost s + 1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖Trajectory.Body.kinetic v.2.1‖ + ‖Z z‖)]
    have hz' := hz.trans (le_abs_self (Z z))
    rw [Real.norm_eq_abs]
    unfold kineticCost at hK ⊢
    nlinarith only [hK,norm_nonneg (Trajectory.Body.kinetic v.2.1),hz',
      mul_nonneg hK (norm_nonneg (b.earlierJet k X v a (head₁) z)),
      mul_le_mul_of_nonneg_left hz' hK]
  have hs₀ : Real.exp (c*A)*H + 2*Real.exp (c*A)*H ≤ Real.exp A*(Real.exp (c*A)*H) := by
    linarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ Real.exp (c*A)*H)]
  refine (mul_le_mul (mul_le_mul hr hk (by positivity) (Real.exp_pos _).le) hs₀
    (by positivity) (by positivity)).trans_eq ?_
  simp only [← mul_assoc,← Real.exp_add]
  ring_nf


theorem panel_coupled {j₀ : ℕ} (hj : j₀ ≤ s.grid.k) (r : s.Shot y)
    (hi : (head₁) ≤ j₀) (hwide : b.PanelWide k X v a H c)
    (hH : 0 ≤ H) (hc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    {α γ δ : ℝ} (hd : (ν₀).real (h.safe j₀)ᶜ ≤ Real.exp (-256*δ))
    (hlow : ∀ p : Ends, Capped ((ν₀).restrict (h.safe j₀)) 128
      (fun z => Reading.report (h.contact r.bound r.arc).positive
        (b.earlierMark k X v a r z) p) α)
    (htwin : ∀ p : Ends, Capped ((twins W (Metric.closedBall p.2 ρ)).restrict
      (h.safe j₀ ×ˢ h.safe j₀)) 128
      (fun z => Reading.report (h.contact r.bound r.arc).positive (b.earlierMark k X v a r z.1) p -
        Reading.report (h.contact r.bound r.arc).positive (b.earlierMark k X v a r z.2) p) γ)
    (p : Ends) :
    ∃ F, Measurable F ∧ Pieces W ρ 128 F α (Real.exp ((c+13)*A)*H)
      (2*(γ + 4*(Real.exp ((c+13)*A)*H)*Real.exp (-δ))) ∧
      ∀ᵐ z ∂(ν₀).restrict (h.safe j₀),
        ‖Reading.report (h.contact r.bound r.arc).positive (b.earlierMark k X v a r z) p‖ ≤ F z := by
  let T (u : Op) := Reading.report (h.contact r.bound r.arc).positive u p
  have ht : Continuous T := by unfold T Reading.report physicalHeatSmoothedKernel; fun_prop
  have hm := (b.earlier_measured k X v a r).mono_measure
    (Measure.restrict_mono (Shot.later_safe h hi) le_rfl)
  exact coupled_data (W:=W) (x:=p.2) (h.safe_meas hj) hd (ht.comp_aestronglyMeasurable hm)
    (hlow p) (PanelWide.row b hwide r p hc hr hH) (htwin p)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_first (hi : i < s.grid.k) (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2) :
    Real.exp (b.grid.atTime 0) ≤ A^2*(t₀) := by
  have hh : 0 < 8*(2+1+B+1) := by have := (s.start 0).hb; positivity
  have hA := s.pos
  have he : Real.exp (-A)^2 ≤ Real.exp 2 * (8*(2+1+B+1)) * s.startTime := by
    rw [Gauge.startTime,Seed.micro,record_length,← mul_div_assoc, mul_right_comm (Real.exp 2),
      mul_div_cancel_right₀ _ hh.ne',← Real.exp_add, sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [Nat.floor_le hA.le]
  have hx : Real.exp (-A) ≤ A*(t₀) := by
    apply le_of_sq_le_sq
    · rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le]
      exact he.trans (mul_le_mul hB (s.grid.first _ hi) s.startTime_pos.le (sq_nonneg _))
    positivity
  rw [b.grid.first]
  have hL : firstTime A θ ≤ -A + Real.log A := by
    linarith only [b.grid.fit.first_interval.2,Real.log_pos b.grid.fit.positive]
  refine (Real.exp_le_exp.mpr hL).trans ?_
  rw [Real.exp_add,Real.exp_log hA]
  exact (mul_le_mul_of_nonneg_right hx hA.le).trans_eq (by ring)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_anchor (hj : (level) (j+1) < s.grid.k)
    (hl : l ∈ b.faces j) (hi : i < l) (hu : i+1 < s.grid.k)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2) :
    ∃ (m₀ : ℕ) (t : ℝ), m₀ < s.grid.k ∧ t ∈ s.grid.arc m₀ ∧ i ≤ m₀ ∧
      (level) (b.panelIndex j i) ≤ m₀ ∧ m₀ ≤ (level) (j+1) ∧ Real.exp t ≤ A^2*(t₀) := by
  rcases le_or_gt ((level) (b.panelIndex j i)) i with h|h
  · have hh : Real.exp (s.grid.logPoint (i+1)) = (t₀) := by
      rw [Mesh.logPoint,min_eq_left hu.le,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
    exact ⟨i,s.grid.logPoint (i+1),Nat.lt_of_succ_lt hu,s.grid.arc_right i,le_rfl,h,
      (hi.trans (Finset.mem_Ico.mp hl).2).le,hh.le.trans
        (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by linarith only [s.large])))⟩
  have he := (b.panel_index_base j i).2.resolve_right (not_le_of_gt h)
  rw [he] at h ⊢
  have hk : (level) 0 < s.grid.k := (b.terminal_levels (Nat.zero_le _)).trans_lt hj
  exact ⟨(level) 0,b.grid.atTime 0,hk,(s.flat_shot b.grid 0).arc,h.le,le_rfl,
    b.terminal_levels (Nat.zero_le _),b.panel_first (Nat.lt_of_succ_lt hu) hB⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_twin_margin {f : ℕ}
    (h₁ : 20000000 ≤ A) (hθ : θ ≤ 1) (hf : 60 ≤ f)
    (ht : A^f*s.grid.t (i+1) ≤ s.grid.t (l+1))
    (hu : Real.exp t ≤ A^2*(t₀)) :
    80*(r₁)*Real.exp t ≤ sensorRadius s l ∧
      20000000*(A^3*(t₀)) ≤ sensorRadius s l := by
  have ha : 1 ≤ A := by linarith only [h₁]
  have hx : (r₁) ≤ A := by
    have hh := Real.rpow_le_rpow_of_exponent_le ha (show θ/2 ≤ 1 by linarith)
    rwa [Real.rpow_one] at hh
  have hc : 20000000*(A^3*(t₀)) ≤ sensorRadius s l := by
    rw [←mul_assoc]
    refine le_trans ?_ (slot_gap s hf ht)
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ A^3)).trans ?_
    rw [←pow_succ']
    exact pow_le_pow_right₀ ha (by decide)
  refine ⟨le_trans ?_ hc,hc⟩
  have hh := (Real.exp_pos t).le
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 80)) hu hh
    (by positivity)).trans ?_
  linarith only [show 0 ≤ A^3*(t₀) by positivity]


variable {f r d : ℕ} {u₀ χ : ℝ} {E : Set (ℕ → Ω)}

local notation "j₁" => (level) (j+1)
local notation "k₀" => b.panelIndex j i
local notation "trial₁" => s.full_trial
local notation "γ₀" => 2*historyExponent m+60

theorem panel_close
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
    (p : Ends) :
    let q := (trial₁) hu
    let V := b.earlierMark (k₀) X v a q
    Capped ((twins W (Metric.closedBall p.2 (sensorRadius s l))).restrict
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
  have hxy : dist p.2 p.2 ≤ sensorRadius s l / 10 := by
    rw [dist_self];exact div_nonneg (le_trans (by positivity) h₂) (by norm_num)
  have hc := b.terminal_double hd u ht' hm₀ ht₁ hw hk hθ hφ hm ha h₁ h₂ hV hH p.2 p hxy hh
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


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_old_fee (c : ℝ) (d : ℕ) :
    ∀ᶠ A in atTop,
      2*(Real.exp (-40*A) + 4*Real.exp ((c+13)*A)*Real.exp (-((c+64)*A))) ≤ (A^(36+d))⁻¹ := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(36+d):ℝ) 40
      (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1/10 by norm_num))]
    with A ha hu
  rw [Real.rpow_natCast] at hu
  rw [←one_div,le_div_iff₀ (by positivity),mul_assoc 4,← Real.exp_add]
  have hw := Real.exp_le_exp.mpr
    (show (c+13)*A + -((c+64)*A) ≤ -40*A by linarith)
  linarith only [hu,mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ A^(36+d))]

theorem panel_old (hd : DecisionJets W φ m B) (hw : A ≤ -w.1)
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
    (hwide : b.PanelWide (k₀) X v a H c)
    (hc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hs : (ν₀).real (h.safe (j₁))ᶜ ≤ Real.exp (-256*((c+64)*A)))
    (hc' : c+13 ≤ u₀)
    (hfee : 2*(Real.exp (-40*A) + 4*Real.exp ((c+13)*A)*Real.exp (-((c+64)*A))) ≤ (A^(36+d))⁻¹)
    (hlow : ∀ p : Ends, Capped ((ν₀).restrict (h.safe (j₁))) 128
      (fun z => Reading.report (h.contact ((trial₁) hu).bound ((trial₁) hu).arc).positive
        (b.earlierMark (k₀) X v a ((trial₁) hu) z) p) (A^r*H)) :
    frozenAhead s i l r d u₀ H 1 ((ν₀).restrict (h.safe (j₁))) E
      (b.earlierMark (k₀) X v a ((trial₁) hu)) := by
  intro p
  have hh' := b.panel_close hd hw hj hl hi hu hf ht hA hθ hθ' hB hφ hm ha hV hH hh hdec
  have hL : s.grid.firstFace (s.grid.logPoint (i+1)) ≤ (j₁) := by
    rw [s.first_full hu]
    exact (hi.trans (Finset.mem_Ico.mp hl).2).le
  obtain ⟨F,hF,hg,hz⟩ := b.panel_coupled hj.le (s.full_trial hu) hL hwide hH.le hc hr hs hlow hh' p
  refine ⟨F,hF,hg.mono le_rfl (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc' s.pos.le)) hH.le) ?_,?_⟩
  · exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hfee hH.le)
  filter_upwards [hz] with z hz _
  rw [frozenEntry,one_mul]
  have hr' : (h.contact ((trial₁) hu).bound ((trial₁) hu).arc).S = s.grid.t (i+1) := by
    change Real.exp (- -s.grid.logPoint (i+1))^2 = _
    rw [neg_neg,Mesh.logPoint,min_eq_left hu.le,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),
      Real.sq_sqrt (s.grid.pos _).le]
  have hh₀ {w₁ w₂ : ℝ} (h₁ : 0 < w₁) (h₂ : 0 < w₂) (he : w₁=w₂) (T : Op) :
      w₁^3*‖physicalHeatSmoothedKernel (warm_pos h₁) T p‖ =
      ‖Reading.report h₂ T p‖ := by
    subst w₂
    rw [Reading.report,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact (hh₀ (s.grid.pos _) _ hr'.symm _).le.trans hz


/-- Conditional localization of the old pulse, including the first time.
The small moment may be established just on the final safe set. -/
theorem panel_ahead (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hd : DecisionJets W φ m B) (hβ : β ≤ 1/100000000)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (c : ℝ) (d : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {D₀ : ℝ} (b : FlatBoard h θ D₀),
      A ≤ -w.1 → ∀ {H a u₀ : ℝ} {v : Input} {X : Column} {j l i r f : ℕ}
        {E : Set (ℕ → Ω)},
      l ∈ b.faces j → i < l → ∀ hi : i+1 < s.grid.k,
      60 ≤ f → A^f*s.grid.t (i+1) ≤ s.grid.t (l+1) →
      let S := h.safe (s.grid.firstFace (b.grid.atTime (j+1)))
      let k := b.panelIndex j i
      let q₁ := s.full_trial hi
      let T := b.earlierMark k X v a q₁
      0 < H → c+13 ≤ u₀ → (ν₀).real Sᶜ ≤ Real.exp (-256*((c+64)*A)) →
      b.EarlierSize k X v a H (2*historyExponent m+60) → b.PanelWide k X v a H c →
      (∀ p : Ends, Capped ((ν₀).restrict S) 128
        (fun z => Reading.report (h.contact q₁.bound q₁.arc).positive (T z) p) (A^r*H)) →
      frozenAhead s i l r d u₀ H 1 ((ν₀).restrict S) E T := by
  obtain ⟨γ,hγ,hy⟩ := Room.scheduled_slot q Ω
  have hc : 61 ≤ 2*historyExponent m+61 := by linarith only [historyExponent_nonneg m]
  have hw := tendsto_rpow_atTop (show 0 < θ/2 by positivity)
  filter_upwards [hy,Board.proxy_decay hc hγ,Board.switch_ready W φ m B,account W φ m B,
    panel_old_fee c d,eventually_ge_atTop (20000000:ℝ),
    hw.eventually (eventually_ge_atTop (2*φ.radius)),
    hw.eventually (eventually_ge_atTop m.d.φ.radius),
    eventually_ge_atTop m.dependency,eventually_ge_atTop (Real.exp 2*(8*(2+1+B+1))),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))]
    with A hslot hdec hswitch hacc hfee hA hφ hm hdep hB hreport
  intro s w h D₀ b hw H a u₀ v X j l i r f E hl hi hi' hf ht S k q₁ T hH hu hs hV hwide hlow
  have hj := b.panel_bound hβ (j+1)
  have he : Real.exp (s.grid.logPoint (i+1)) = Real.sqrt (s.grid.t (i+1)) := by
    rw [Mesh.logPoint,min_eq_left hi'.le,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
  have hh := hslot h q₁.bound q₁.arc (hswitch s) (by
    rw [he]
    exact slot_mini (by linarith only [hA]) ((Finset.mem_Ico.mp hl).2.trans hj) hf ht)
  exact b.panel_old hd hw hj hl hi hi' hf ht hA hθ hθ'
    (hB.trans (by nlinarith only [hA])) hφ hm hdep hV hH hh hdec hwide
    (hacc s) hreport hs hu hfee hlow

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

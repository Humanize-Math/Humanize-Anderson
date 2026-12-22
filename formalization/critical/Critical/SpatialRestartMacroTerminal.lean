import Critical.TangentSlotPulseRadii
import Critical.SpatialRestartMacroSpread
import Critical.SpatialRestartMacroChords
import Critical.TangentSlotNearMark
import Critical.TangentDuoWide
import Critical.TangentDuoResponse
import Critical.TangentSlotPulseLine

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroTerminalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroTerminalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroTerminalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_radii (hw : A ≤ -w.1) (hl : l ≤ s.grid.k)
    (ht : t ∈ s.grid.arc l) (hφ : 4*φ.radius ≤ A) (hm : 2*m.d.φ.radius ≤ A)
    (hdep : m.dependency ≤ A) (ha : 24 ≤ A) {d : ℕ}
    (hd : t ≤ b.grid.atTime i + d*Real.log A) :
    b.TerminalRadii k i l (d+3) (pulseRadius s l (h.contact hl ht).S) := by
  have h₁ : 1 ≤ A := by linarith
  have h₂ : 2 ≤ A := by linarith
  have he : A^2/2 ≤ A^(d+3)/2/2 := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans ?_
    rw [←pow_succ]
    exact pow_le_pow_right₀ h₁ (by omega)
  refine ⟨b.terminal_window.trans he,?_,?_⟩
  · intro j hj a h₃
    exact (b.terminal_channel hw hφ hm (hj.trans hl) (Fin.last j) a h₃).trans
      (div_le_div_of_nonneg_right he (by positivity))
  intro a hu _
  have hx : Real.exp t ≤ A^d * Real.exp (b.grid.atTime a) := by
    have hh := Real.exp_le_exp.mpr (hd.trans (add_le_add (b.grid.ordered hu) le_rfl))
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log s.pos,mul_comm] at hh
    exact hh
  have hc : Real.exp (b.grid.atTime a)/2 ≤ (b.grid.cells a:ℝ)⁻¹ :=
    (ceil_radius ((b.grid.interval a).2.trans (by nlinarith only [mul_pos q.beta s.pos]))).1
  have hS : Real.sqrt ((h.contact hl ht).S) = Real.exp t := by
    change Real.sqrt (RealAxis.HeatSymbol.time (-t)) = _
    rw [RealAxis.HeatSymbol.time,neg_neg,Real.sqrt_sq (Real.exp_pos _).le]
  have hr := pulse_radius_upper (S:=(h.contact hl ht).S) (s.grid.onArc hl ht).before hl hdep
  rw [hS] at hr
  refine hr.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_)
  rw [div_eq_mul_inv _ (b.grid.cells a:ℝ),← mul_assoc]
  have h₃ : 6*A^2*A^d*2 ≤ A^(d+3)/2 := by
    rw [pow_add,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg (sq_nonneg A)
      (zero_le_one.trans (one_le_pow₀ h₁ (n:=d))))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  linarith only [mul_le_mul_of_nonneg_right h₃ (Real.exp_pos (b.grid.atTime a)).le]

end

section
local notation "η₁" => (1/100000000 : ℝ)
variable {D o : ℕ} {c' price : ℝ}

theorem delta_cap (n : ℕ) (hn : n ≠ 0)
    (hi : Capped (ν₀) n (b.terminalValue i X (b.terminalWalk X i) l) Y)
    (hk : Capped (ν₀) n (b.terminalValue k X (b.terminalWalk X k) l) Y) :
    Capped (ν₀) n (b.terminalDelta i k X l) (2*Y) := by
  have he : b.terminalDelta i k X l = fun z =>
      b.terminalValue i X (b.terminalWalk X i) l z - b.terminalValue k X (b.terminalWalk X k) l z := by
    funext z
    have hh (t : ℝ) (T : UnitTorusOperator) : (t:ℂ) • T = t • T := by
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
    rw [terminalDelta,smul_sub,hh,hh]
    rfl
  rw [he,two_mul]
  exact hi.sub hk hn

theorem terminal_limited (hd : DecisionJets W φ m B)
    (F : UnitTorus → UnitTorusL2) (X : Column) (hi : i ≤ k)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (p : Ends) (hg : b.TerminalRadii k i l D (pulseRadius s l (h.contact hl ht).S))
    (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, TerminalLeg (h.contact hl ht) z F x A L γ)
    (hY : Bound ν₀ 128 (fun z => Shot.factor A (r₀) w.2.1.2.1 X * b.hitSum k X i D p.2 z)
      (A^o*H))
    (hV : Capped (ν₀) 128 (b.terminalDelta i k X l) (2*(Real.exp (c*A)*H)))
    (hU : ∀ z, ‖h.jointRate (π₁) l z‖ ≤ Real.exp (c'*A))
    {E : Set (ℕ → Ω)} (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*(2*(price+16)*A)))
    {Z : ℝ} (hZ₀ : 0 ≤ Z)
    (ha : ∀ᵐ z ∂(ν₀).restrict (h.safe l), z ∉ E →
      let a := h.contact hl ht
      ‖h.heatLine a l z F p‖ ≤ Z/a.S^3)
    (hv : Capped (ν₀) 256 (b.terminalDelta i k X l) (2*Real.exp ((price+16)*A)*H))
    (hprice : 0 ≤ price) (hc : c*A ≤ γ*A^2) (hc' : c'*A ≤ γ*A^2) (hH : 0 ≤ H) :
    let a := h.contact hl ht
    Capped ((ν₀).restrict (h.safe l)) 128
      (fun z => ⟪a.G z (F p.1),b.terminalDelta i k X l z (a.G z (F p.2))⟫_ℂ)
      ((Z+11*L^2)*A^o*H/a.S^3) := by
  intro a
  obtain ⟨_,hs',hn'⟩ := hd h hl
  have hu : a.S ≤ 1 := h.observation_time hl ht
  have hy : ∀ᵐ z ∂ν₀, 0 ≤ Shot.factor A (r₀) w.2.1.2.1 X*b.hitSum k X i D p.2 z := by
    filter_upwards [b.slice_bound k X i D p.2] with z hz
    exact mul_nonneg (Shot.factor_pos _ _ _ _).le ((norm_nonneg _).trans hz)
  have hS := a.positive
  have hfee : 0 ≤ Z/a.S^3 := by positivity
  obtain ⟨Y,hZ,hz⟩ := hv
  have hb : ∀ᵐ z ∂(ν₀).restrict (h.safe l),
      ‖⟪a.G z (F p.1),b.terminalDelta i k X l z (a.G z (F p.2))⟫_ℂ‖ ≤ (L/a.S)^2 * Y z := by
    filter_upwards [ae_restrict_of_ae hz] with z hq
    refine (norm_inner_le_norm _ _).trans ?_
    have hw := (b.terminalDelta i k X l z).le_opNorm (a.G z (F p.2))
    refine (mul_le_mul (hp z p.1).1 (hw.trans (mul_le_mul hq (hp z p.2).1
      (norm_nonneg _) ((norm_nonneg _).trans hq))) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hx : 0 ≤ 3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2))) := by positivity
  refine (pulse_moment hY hV hm he hy ?_
    hZ hb hfee hx (Real.exp_pos (c'*A)).le (sq_nonneg _)).mono
    (pulse_order (by linarith only [s.large]) hS hu hH hprice o hc hc')
  filter_upwards [ha,ae_restrict_of_ae hy,ae_restrict_of_ae
    (b.terminal_silent F X hi hl ht hn p hg hγ hL hp),
    ae_restrict_mem (h.safe_meas hl)] with z hz hy' hh ht' he'
  have hg' := hz he'
  rw [← hs'] at ht'
  exact (hh (h.frozenSafe_good ht') (hn' _ z)).trans (add_le_add (mul_le_mul_of_nonneg_right hg' hy')
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hU z) hy')) hx))

end

section
local notation "η₁" => (1/100000000 : ℝ)
variable {d o : ℕ} {price : ℝ}

theorem terminal_power (hd : DecisionJets W φ m B)
    (F : UnitTorus → UnitTorusL2) (X : Column) (hi : i ≤ k)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (hw : A ≤ -w.1) (hφ : 4*φ.radius ≤ A) (hm' : 2*m.d.φ.radius ≤ A)
    (hdep : m.dependency ≤ A) (ha : 24 ≤ A) (hd' : t ≤ b.grid.atTime i + d*Real.log A)
    (hG : (Room.motionBudget s:ℝ)*‖h.combined (π₁) l‖ ≤ (β/2)^2 * Shot.speed m A)
    (h₁ : annularGain A 64 ≤ Real.exp (13*A)) (h₂ : annularGain A 128 ≤ Real.exp (13*A))
    (hf : |Shot.factor A (r₀) w.2.1.2.1 X| ≤ H)
    (p : Ends) (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, TerminalLeg (h.contact hl ht) z F x A L γ)
    (hY : Bound ν₀ 128 (fun z => Shot.factor A (r₀) w.2.1.2.1 X * b.hitSum k X i (d+3) p.2 z)
      (A^o*H))
    {E : Set (ℕ → Ω)} (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*(2*(price+16)*A)))
    {Z : ℝ} (hZ₀ : 0 ≤ Z)
    (he' : ∀ᵐ z ∂(ν₀).restrict (h.safe l), z ∉ E →
      let a := h.contact hl ht
      ‖h.heatLine a l z F p‖ ≤ Z/a.S^3)
    (hprice : historyExponent m+23 ≤ price)
    (hc : 2*historyExponent m+60 ≤ γ*A) :
    let a := h.contact hl ht
    Capped ((ν₀).restrict (h.safe l)) 128
      (fun z => ⟪a.G z (F p.1),b.terminalDelta i k X l z (a.G z (F p.2))⟫_ℂ)
      ((Z+11*L^2)*A^o*H/a.S^3) := by
  have hH := (abs_nonneg _).trans hf
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [ha] : 1 ≤ A)
  have hg := b.terminal_radii (k:=k) hw hl ht hφ hm' hdep ha hd'
  have hu : ∀ z, ‖h.jointRate (π₁) l z‖ ≤ Real.exp ((historyExponent m+16)*A) :=
    fun z => (h.jointRate_bound (π₁) hl z).trans (hG.trans
      (mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])))
  have hv := b.delta_cap 128 (by decide)
    (b.terminal_scaled i X hl hG h₁ hf) (b.terminal_scaled k X hl hG h₁ hf)
  have he₀ := historyExponent_nonneg m
  have h₃ : (2*historyExponent m+60)*A ≤ γ*A^2 := by
    rw [sq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hc s.pos.le
  have h₄ : (historyExponent m+16)*A ≤ γ*A^2 :=
    (mul_le_mul_of_nonneg_right (by linarith only [he₀] :
      historyExponent m+16 ≤ 2*historyExponent m+60) s.pos.le).trans h₃
  refine b.terminal_limited hd F X hi hl ht hn p hg hγ hL hp hY hv hu hm he hZ₀ he' ?_
    (by linarith only [he₀,hprice]) h₃ h₄ hH
  have hest (r : ℕ) : Capped (ν₀) 256
      (b.terminalValue r X (b.terminalWalk X r) l) (Real.exp ((price+16)*A)*H) := by
    let d := Shot.factor A (r₀) w.2.1.2.1 X
    have hr : ∀ᵐ z ∂ν₀, ‖b.terminalValue r X (b.terminalWalk X r) l z‖ ≤
        H*‖(b.terminalMotion r X).response l z‖ := by
      refine .of_forall fun z => ?_
      change ‖d • (b.terminalMotion r X).response l z‖ ≤ _
      rw [_root_.norm_smul d ((b.terminalMotion r X).response l z),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    refine ((b.terminal_response_256 r X hl hG h₂).weighted hH hr).mono ?_
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hprice]) s.pos.le)) hH
  rw [mul_assoc]
  exact b.delta_cap 256 (by decide) (hest i) (hest k)

end

section
local notation "η₁" => (1/100000000 : ℝ)



theorem earlier_delta (i k : ℕ) (X : Column) (v : Input) (l : ℕ) (z : ℕ → Ω) :
    b.earlierJet k X v (Shot.factor A (r₀) w.2.1.2.1 X) l z - b.earlierJet i X v (Shot.factor A (r₀) w.2.1.2.1 X) l z =
      b.terminalDelta i k X l z := by
  rw [earlierJet,earlierJet,correctedJet,correctedJet,terminalDelta,smul_sub]
  abel

theorem terminal_live_delta (i k : ℕ) (X : Column) (v : Input)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends) (z : ℕ → Ω) :
    let a := h.contact hl ht
    let F := Shot.markedSource a
    h.terminalLive hl ht v ((b.terminalMotion k X).response l) (Shot.factor A (r₀) w.2.1.2.1 X) p z -
      h.terminalLive hl ht v ((b.terminalMotion i X).response l) (Shot.factor A (r₀) w.2.1.2.1 X) p z =
      -⟪a.G z (F p.1),b.terminalDelta i k X l z (a.G z (F p.2))⟫_ℂ := by
  intro a F
  have he : Shot.markedLeg a z v.2.1 (b.earlierJet k X v (Shot.factor A (r₀) w.2.1.2.1 X) l z) -
      Shot.markedLeg a z v.2.1 (b.earlierJet i X v (Shot.factor A (r₀) w.2.1.2.1 X) l z) = b.terminalDelta i k X l z * a.G z := by
    rw [Shot.markedLeg,Shot.markedLeg,add_sub_add_left_eq_sub,←sub_mul,b.earlier_delta]
  change -⟪a.G z (F p.1),Shot.markedLeg a z v.2.1 (b.earlierJet k X v (Shot.factor A (r₀) w.2.1.2.1 X) l z) (F p.2)⟫_ℂ -
    -⟪a.G z (F p.1),Shot.markedLeg a z v.2.1 (b.earlierJet i X v (Shot.factor A (r₀) w.2.1.2.1 X) l z) (F p.2)⟫_ℂ = _
  rw [show ∀ x y : ℂ, -x - -y = -(x-y) from fun x y => by abel,
    ←inner_sub_right, ←ContinuousLinearMap.sub_apply, he]
  rfl

theorem terminal_report_delta (i k : ℕ) (X : Column) (v : Input)
    (r : s.Shot y) (p : Ends) (z : ℕ → Ω) :
    let a := h.contact r.bound r.arc
    let F := normalPulse a
    Reading.report a.positive (b.earlierMark k X v (Shot.factor A (r₀) w.2.1.2.1 X) r z) p -
      Reading.report a.positive (b.earlierMark i X v (Shot.factor A (r₀) w.2.1.2.1 X) r z) p =
      -(((a.S^3:ℝ):ℂ)*⟪a.G z (F p.1),b.terminalDelta i k X (s.grid.firstFace y) z (a.G z (F p.2))⟫_ℂ) := by
  intro a F
  let l := s.grid.firstFace y
  let U := b.earlierJet i X v (Shot.factor A (r₀) w.2.1.2.1 X) l z
  have he (j : ℕ) :
      Reading.report a.positive (b.earlierMark j X v (Shot.factor A (r₀) w.2.1.2.1 X) r z) p =
        Reading.report a.positive (Reading.carry a a (b.earlierMark i X v (Shot.factor A (r₀) w.2.1.2.1 X) r z)) p +
        Reading.drift a a z (b.earlierMark i X v (Shot.factor A (r₀) w.2.1.2.1 X) r z) p -
        Reading.jump a z (b.earlierJet j X v (Shot.factor A (r₀) w.2.1.2.1 X) l z-U) p :=
    Reading.entry_restart a a z rfl rfl v.2.1 (b.earlierJet j X v (Shot.factor A (r₀) w.2.1.2.1 X) l z) U p
  have hz : Reading.jump a z 0 p = 0 := by simp [Reading.jump]
  have hp := pulse_jump a z p 0 (b.terminalDelta i k X l)
  simp only [Pi.zero_apply,sub_zero,pulseChange] at hp
  rw [he k,he i]
  unfold U
  rw [b.earlier_delta,sub_self,hz,sub_zero,hp,sub_right_comm,sub_self,zero_sub]

end


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

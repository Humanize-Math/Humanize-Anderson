import Critical.SpatialRestartMacroTerminal
import Critical.TangentDuoPlateWide
import Critical.TangentDuoEnergy
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartPlateChordFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance plateChordSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateChordBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
theorem whole_radii (hw : A ≤ -w.1) (hl : l ≤ s.grid.k)
    (ht : t ∈ s.grid.arc l) (hφ : 4*φ.radius ≤ A) (hm : 2*m.d.φ.radius ≤ A)
    (hdep : m.dependency ≤ A) (ha : 28 ≤ A) {d : ℕ}
    (hd : t ≤ b.grid.atTime i + d*Real.log A) :
    b.TerminalRadii k i l (d+3) (pulseRadius s l (h.contact hl ht).S+A^2*Real.exp t) := by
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
  have hr := pulse_radius_upper (l:=l) (S:=(h.contact hl ht).S) (s.grid.onArc hl ht).before hl hdep
  rw [hS] at hr
  have hu' : pulseRadius s l (h.contact hl ht).S + A^2*Real.exp t ≤ 7*A^2*Real.exp t := by linarith only [hr]
  refine hu'.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_)
  rw [div_eq_mul_inv _ (b.grid.cells a:ℝ),← mul_assoc]
  have h₃ : 7*A^2*A^d*2 ≤ A^(d+3)/2 := by
    rw [pow_add,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg (sq_nonneg A)
      (zero_le_one.trans (one_le_pow₀ h₁ (n:=d))))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  linarith only [mul_le_mul_of_nonneg_right h₃ (Real.exp_pos (b.grid.atTime a)).le]


theorem whole_silent {D : ℕ} (F : UnitTorus → UnitTorusL2) (X : Column) (hi : i ≤ k)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (x : UnitTorus) (hg : b.TerminalRadii k i l D (pulseRadius s l (h.contact hl ht).S+A^2*Real.exp t))
    (hγ : 0 < γ) (hL₀ : 0 < L) (hp : ∀ z x, TerminalLeg (h.contact hl ht) z F x A L γ) :
    ∀ᵐ z ∂ν₀, h.frozenGood l z →
      h.frozenNoise (π₁) l z = h.jointRate (π₁) l z →
      ∀ p : Ends, dist p.2 x ≤ A^2*Real.exp t →
      let a := h.contact hl ht
      let V := b.terminalDelta i k X l
      let U := h.jointRate (π₁) l z
      let H := Shot.factor A (r₀) w.2.1.2.1 X*b.hitSum k X i D x z
      ‖⟪a.G z (F p.1),V z (a.G z (F p.2))⟫_ℂ‖ ≤ ‖h.heatLine a l z F p‖*H +
        3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2)))*(‖V z‖+‖U‖*H) := by
  filter_upwards [b.spot_remainder X hi hg x, h.muted_noise (π₁) hl hn,
    h.telescope_noise (π₁) hl, b.slice_bound k X i D x] with z hz hmute htel he
  intro hs hm p hx a V U H
  let σ := Shot.factor A (r₀) w.2.1.2.1 X
  have hσ : 0 ≤ σ := (Shot.factor_pos _ _ _ _).le
  let e := b.heatSlice k X i D x z
  obtain ⟨hb₁,f,hf,hf'⟩ := hp z p.1
  obtain ⟨hb₂,g,hg,hg'⟩ := hp z p.2
  have hx : ⟪(f:H₀),(V z+(σ:ℂ) • U e) (g:H₀)⟫_ℂ = 0 := by
    have hu : ⟪(f:H₀),h.jointRate (π₁) l z (b.heatRemainder k i X D x z)
        (g:H₀)⟫_ℂ = 0 := by
      rw [←hm]
      let u := b.heatRemainder k i X D x z
      have hr : Real.sqrt (s.grid.t l) ≤ A^2*Real.sqrt a.S :=
        (Real.sqrt_le_sqrt (s.grid.onArc hl ht).before).trans
          (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (hn.trans (Nat.floor_le s.pos.le))))
      refine silent_cross hl hr (hmute hs u p.2 _ ?_) _ (fun j => h.incidence (π₁) j z u)
        (htel hs u l le_rfl) hf hg
      intro r hr' y hy
      exact hz r hr' y ((dist_triangle y p.2 x).trans (add_le_add hy hx))
    unfold V σ U e
    rw [b.split_response]
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,hu,mul_zero]
  have hS := a.positive
  have hL : (L/a.S)*Real.exp (-(γ*A^2)) ≤ (L/a.S) :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hb := silent_total_fee (L:=(L/a.S)) (E:=(L/a.S)*Real.exp (-(γ*A^2)))
    (by positivity) (by positivity) hL hb₁ hb₂ hf' hg' σ (V z) (U e) hσ hx
  refine hb.trans (add_le_add ?_ ?_)
  · change σ*‖h.heatLine a l z F p e‖ ≤ _
    exact (mul_le_mul_of_nonneg_left (((h.heatLine a l z F p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
        (by unfold H σ;ring)
  have he' : σ*‖U e‖ ≤ ‖U‖*H :=
    (mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
      (by unfold H σ;ring)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ‖V z‖) he')
    (show 0 ≤ 3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2))) by positivity))


end
end FlatBoard
end Gauge
end Critical.Shield.Method.Vary


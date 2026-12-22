import Critical.TangentDuoPlateSample
import Critical.SpatialRestartFinite

noncomputable section
namespace Critical.Tangent.Even.Pieces
open MeasureTheory Set
open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance platePayUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ρ a b c e g r u v A : ℝ} {Y Z : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The factor u pays for both moment orders and both error terms.
Scaling is linear, so the cost of a finite family is additive. -/
def PlatePaid (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (ρ A c g u : ℝ) (Y : (ℕ → Ω) → ℝ) :=
  Allowance W ρ 128 Y (u*g) (u*Real.exp ((c+16)*A))
    (u*Real.exp (-30*A)) (u*Real.exp (-30*A))

theorem PlatePaid.mono (h : PlatePaid W ρ A c g u Y) (hg : 0 ≤ g) (hu : u ≤ v) :
    PlatePaid W ρ A c g v Y :=
  Allowance.mono h (mul_le_mul_of_nonneg_right hu hg)
    (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)

theorem PlatePaid.join (h : PlatePaid W ρ A c g u Y) (h' : PlatePaid W ρ A c g v Z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PlatePaid W ρ A c g (u+v) (fun z => ‖Y z‖ + ‖Z z‖) := by
  obtain ⟨F,Q,hF,hQ,h₁⟩ := h
  obtain ⟨G,T,hG,hT,h₂⟩ := h'
  have hh := RawMajor.merge hF.norm (by decide) hG.norm hu hv
  refine ⟨_,fun z => ‖Q z‖+‖T z‖,hh,?_,?_⟩
  · rw [add_mul]
    exact hQ.norm.add hT.norm (by decide)
  filter_upwards [h₁,h₂] with z hx hy
  simp only [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (add_le_add hx hy).trans_eq (by ring)

theorem PlatePaid.sum {I : Type} (t : Finset I) (V : I → (ℕ → Ω) → ℝ)
    (h : ∀ i ∈ t, PlatePaid W ρ A c g u (V i)) :
    PlatePaid W ρ A c g ((t.card:ℝ)*u) (fun z => ∑ i ∈ t, ‖V i z‖) := by
  unfold PlatePaid at *
  simp only [mul_assoc]
  exact Allowance.finite_window t V h

theorem PlatePaid.flat (hu : 0 ≤ u) (ha : 0 ≤ a)
    (h₁ : a ≤ u*g) (h₂ : a ≤ u*Real.exp ((c+16)*A)) :
    PlatePaid W ρ A c g u (fun _ => a) := by
  have h₃ : RawMajor W ρ 128 (fun _ => a) (u*g) (u*Real.exp ((c+16)*A)) 0 := by
    refine RawMajor.single (G:=fun _ => a) (x:=0)
      measurable_const measurable_const (fun _ _ _ => rfl)
      (Bound.constant ((Real.norm_of_nonneg ha).le.trans h₁))
      (Bound.constant ((Real.norm_of_nonneg ha).le.trans h₂)) ?_
    simpa only [sub_self] using (Bound.zero (μ:=tapeLaw W) (p:=128) (H:=ℝ))
  exact (Allowance.of_raw (X:=fun _ => a) h₃ (.of_forall fun _ => le_rfl)).mono
    le_rfl le_rfl (by positivity) (by positivity)


theorem PlatePaid.dilate (h : PlatePaid W ρ A c g u Y) (ha : 0 ≤ a) :
    PlatePaid W ρ A c g (a*u) (fun z => a*‖Y z‖) := by
  obtain ⟨F,Q,hF,hQ,hp⟩ := h
  have hc := hQ.norm.scale a
  rw [Real.norm_of_nonneg ha] at hc
  unfold PlatePaid
  simp only [mul_assoc]
  refine ⟨_,_,hF.norm.scale ha,hc,?_⟩
  filter_upwards [hp] with z hz
  simp only [smul_eq_mul,Real.norm_of_nonneg (mul_nonneg ha (norm_nonneg _))]
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left hz ha

theorem PlatePaid.spend
    (h : PlatePaid W ρ A c g u Y) (h₀ : Bound ν₀ 128 Z e)
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : b*e ≤ Real.exp (-30*A)) :
    PlatePaid W ρ A c g (a*u+1) (fun z => a*‖Y z‖ + b*‖Z z‖) := by
  have hh := Allowance.pulse h h₀ ha hb
  unfold PlatePaid
  rw [add_mul _ _ g,add_mul _ _ (Real.exp ((c+16)*A)),add_mul _ _ (Real.exp (-30*A))]
  simp only [one_mul,mul_assoc]
  exact hh.mono (le_add_of_nonneg_right hg)
    (le_add_of_nonneg_right (Real.exp_pos _).le)
    (le_add_of_nonneg_right (Real.exp_pos _).le)
    (add_le_add le_rfl he)

/-- A 256th moment and a small exceptional set suffice. Neither the
choice of a clear interval nor the majorized quantity must be measurable. -/
theorem PlatePaid.ignore (h : PlatePaid W ρ A c g u Y)
    (hg : 0 ≤ g) (hA : 0 ≤ A) {E : Set (ℕ → Ω)} (hE : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((c+64)*A)))
    (hZ : Capped ν₀ 256 Z (Real.exp ((c+25)*A)))
    (hp : ∀ᵐ z ∂ν₀, z ∉ E → ‖Z z‖ ≤ ‖Y z‖) :
    PlatePaid W ρ A c g (u+1) Z := by
  obtain ⟨M,hM,hm⟩ := hZ
  have hc := (hM.short _ he).indicator hE
  have hc' : Real.exp ((c+25)*A)*Real.exp (-((c+64)*A)) ≤ Real.exp (-30*A) := by
    rw [←Real.exp_add,Real.exp_le_exp]; linarith
  obtain ⟨F,Q,hF,hQ,hq⟩ := h
  have hu : u ≤ u+1 := by linarith
  refine ⟨_,fun z => ‖Q z‖ + ‖E.indicator M z‖,
    hF.mono (mul_le_mul_of_nonneg_right hu hg)
      (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le),?_,?_⟩
  · rw [add_mul,one_mul]
    exact hQ.norm.add (hc.mono hc').norm (by decide)
  filter_upwards [hp,hm,hq] with z h₁ h₂ h₃
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz]
    exact h₂.trans ((le_abs_self _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_add_of_nonneg_left (norm_nonneg _))))
  rw [← add_assoc]
  exact ((h₁ hz).trans h₃).trans (le_add_of_nonneg_right (norm_nonneg _))

end Critical.Tangent.Even.Pieces
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateGatewayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Board Even Even.Pieces
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h
local instance plateGatewaySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateGatewayBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable {k i D o : ℕ} {H : ℝ}


variable {ρ a₁ a₂ r₁ δ : ℝ}

/-- The geometry distinguishes entries readable in one ball from those
whose calibration must be charged using a preceding time. -/
theorem plate_gate (k : ℕ) (X : Column) (i : ℕ) (x : UnitTorus)
    (hA : Price A (D+1) 60) (hr : 1 ≤ θ*Real.log A)
    (hp : ∀ j < k, 1/(4*A) ≤ |(s.flat_shot b.grid j).denominator h|)
    (h₁ : 0 ≤ a₁) (h₂ : Real.exp (10*A) ≤ a₂) (hrd : 0 ≤ r₁+δ)
    (hb : ∀ j ∈ Set.Ico i k, ∀ t, Bound ν₀ 128 ((b.terminalWalk X k j).read t) a₁)
    (hv : ∀ t, ∀ e ∈ b.batch k i, b.hits D x t e ≠ 0 → ρ < ((pairs₀) k).radius e.1 →
      Allowance W ρ 128 (fun z => b.terminalReading e.1.1.1 X (place e.1 t) z /
          Shot.factor A (r₀) w.2.1.2.1 X) a₁ a₂ r₁ δ) :
    Allowance W ρ 128 (b.hitSum k X i D x) (A^(4*D+19)*a₁) (A^(4*D+19)*a₂)
      (A^(4*D+19)*(r₁+δ) + Real.exp (-60*A)) (Real.exp (-60*A)) := by
  let V := b.terminalMotion k X
  let G := FlatTape.sampleRows b.grid (b.terminalWalk X k)
  have h₄ : 4 ≤ A := by linarith only [s.large]
  have hc := b.hit_weight hr hp i D x
  have he := gated_cells (W:=W) (ρ:=ρ) (h.channels (last)) G ((pairs₀) k)
    (b.batch k i) (Finset.filter_subset _ _) (b.hits D x) (b.hits_meas D x)
    (V.offset : Measure UnitTorus) (show 2 ≤ A^2 by nlinarith only [h₄])
    (Real.exp_pos (-(60:ℝ)*A)) h₁ ((Real.exp_pos (10*A)).le.trans h₂) hrd hc (by
      intro t e he hx
      have hi := Finset.mem_filter.mp he
      have hj := (FlatTape.pair_before b.grid b.ready h k e hi.1).1
      rcases le_or_gt (((pairs₀) k).radius e.1) ρ with hl|hl
      · have hm : Measurable (G.G e.1 t) := (G.measured e.1).comp measurable_prodMk_left
        have hu : Bound ν₀ 256 (G.G e.1 t) a₂ :=
          (Bound.constant (μ:=ν₀) (p:=256) (x:=Real.exp (10*A))
            ((Real.norm_of_nonneg (Real.exp_pos _).le).le.trans h₂)).major hm.aestronglyMeasurable
            (.of_forall fun z => by
              rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
              exact G.bound e.1 t z)
        exact small_cell _ G ((pairs₀) k) e.1 t hl (hb _ ⟨hi.2,hj⟩ (place e.1 t)) hu hrd
      refine recurrent_cell _ G ((pairs₀) k) e.1 t ((hv t e he hx hl).major ?_)
      filter_upwards [b.terminal_row_formula X hj] with z hz
      change ‖(b.terminalWalk X k e.1.1.1).read (place e.1 t) z‖ ≤ _
      rw [hz (place e.1 t)]
      by_cases hg : z ∈ b.good
      · rw [indicator_of_mem hg, Real.norm_eq_abs, Real.norm_eq_abs]
        exact Shot.trim_self _ _
      rw [indicator_of_not_mem hg,norm_zero]
      exact norm_nonneg _)
  have hg := he.mono (pair_price h₄ h₁ (4*(D+1)+11))
    (pair_price h₄ ((Real.exp_pos _).le.trans h₂) (4*(D+1)+11)) (hA hrd) le_rfl
  rw [show 4*(D+1)+11+4 = 4*D+19 by omega] at hg
  exact hg


theorem plate_basket (k : ℕ) (X : Column) (i : ℕ) (x : UnitTorus) {c g u : ℝ}
    (hA : Price A (D+1) 60) (hr : 1 ≤ θ*Real.log A)
    (hp : ∀ j < k, 1/(4*A) ≤ |(s.flat_shot b.grid j).denominator h|)
    (hg : 0 ≤ g) (hu : 1 ≤ u) (hc : 0 ≤ c)
    (hb : ∀ j ∈ Set.Ico i k, ∀ t, Bound ν₀ 128 ((b.terminalWalk X k j).read t) (u*g))
    (hv : ∀ t, ∀ e ∈ b.batch k i, b.hits D x t e ≠ 0 → ρ < ((pairs₀) k).radius e.1 →
      PlatePaid W ρ A c g u (b.panelSlot X e.1.1.1 (place e.1 t))) :
    PlatePaid W ρ A c g (3*A^(4*D+19)*u) (b.hitSum k X i D x) := by
  let a := A^(4*D+19)
  let r := Real.exp (-30*A)
  have h₁ : 1 ≤ A := by linarith only [s.large]
  have ha : 1 ≤ a := one_le_pow₀ h₁
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have h₂ : Real.exp (10*A) ≤ u * Real.exp ((c+16)*A) := by
    refine le_trans (b:=Real.exp ((c+16)*A)) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) s.pos.le)) ?_
    exact le_mul_of_one_le_left (Real.exp_pos _).le hu
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hpay := b.plate_gate k X i x (ρ:=ρ) hA hr hp (by positivity : 0 ≤ u*g) h₂
    (by positivity : 0 ≤ u*r+u*r) hb hv
  have hu' : a*u ≤ 3*a*u := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (zero_le_one.trans ha) (by norm_num)) hu₀
  have hres : Real.exp (-60*A) ≤ a*u*r :=
    (Real.exp_le_exp.mpr (by linarith only [s.pos] : -60*A ≤ -30*A)).trans
      (le_mul_of_one_le_left hr₀ (one_le_mul_of_one_le_of_one_le ha hu))
  refine hpay.mono ?_ ?_ ?_ ?_
  · rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hu' hg
  · rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hu' (Real.exp_pos _).le
  · exact (add_le_add le_rfl hres).trans_eq (by unfold r a;ring)
  exact hres.trans (mul_le_mul_of_nonneg_right hu' hr₀)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary


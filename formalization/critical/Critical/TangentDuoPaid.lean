import Critical.TangentDuoHeatLine
import Critical.TangentThermalFreshCharge
import Critical.TangentFlatCells

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoPaidSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoPaidBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable {k i D o : ℕ} {H : ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem hit_weight (hr : 1 ≤ θ*Real.log A)
    (hp : ∀ j < k, 1/(4*A) ≤ |(s.flat_shot b.grid j).denominator h|)
    (i D : ℕ) (x t : UnitTorus) :
    totalWeight ((pairs₀) k) (b.batch k i) (b.hits D x t) ≤ A^(4*(D+1)+11) := by
  classical
  have ha := s.pos
  have h₄ : 4 ≤ A := by linarith only [s.large]
  have h₁ : 1 ≤ A := by linarith only [h₄]
  let V := (b.batch k i).filter (fun p => b.hits D x t p ≠ 0)
  have hV : V ⊆ Lattice.hits b.grid.cells (annulus A θ) x t (A^D) := by
    intro p he
    obtain ⟨hv,hh⟩ := Finset.mem_filter.mp he
    have hu : p ∈ ((pairs₀) k).active := (Finset.mem_filter.mp hv).1
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,?_⟩
    exact of_not_not fun h' => hh (if_neg h')
  have hc : (V.card:ℝ) ≤ (endIndex:ℝ) * ((2*A^D+1)^4*((2:ℝ)*annulus A θ)^4) :=
    (Nat.cast_le.mpr (Finset.card_le_card hV)).trans (hit_count b.ready x t (pow_pos ha D))
  let f (p : Ix × Ix) :=
    ‖b.hits D x t p‖ * ‖-((pairs₀) k).weight p.1 p.2 / ((pairs₀) k).denom p.1‖
  change (∑ p ∈ b.batch k i, f p) ≤ _
  rw [← Finset.sum_subset (show V ⊆ b.batch k i from Finset.filter_subset _ _) (by
    intro p hp h'
    have hz : b.hits D x t p = 0 := by
      by_contra hn
      exact h' (Finset.mem_filter.mpr ⟨hp,hn⟩)
    simp [f,hz])]
  refine le_trans (Finset.sum_le_card_nsmul V f (4*A) ?_) ?_
  · intro p he
    have ht : p ∈ ((pairs₀) k).active :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    have hd := hp _ (FlatTape.pair_before b.grid b.ready h k p ht).1
    have hl : (1:ℝ) ≤ annulus A θ := by exact_mod_cast b.ready.annulus
    have hu : mass (annulus A θ) ≤ 1 := inv_le_one_of_one_le₀
      (one_le_pow₀ (by linarith only [hl] : 1 ≤ (2:ℝ)*annulus A θ))
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (b.hits_size D x t p)) ?_
    rw [neg_div,norm_neg,Real.norm_eq_abs]
    change |mass (annulus A θ)/(s.flat_shot b.grid p.1.1.1).denominator h| ≤ _
    rw [abs_div,abs_of_nonneg (by unfold mass; positivity : 0 ≤ mass (annulus A θ))]
    exact (div_le_div₀ zero_le_one hu (by positivity) hd).trans_eq (by field_simp)
  rw [nsmul_eq_mul]
  have hn := (b.grid.number q.beta hr).trans (show 2*A ≤ A^2 by nlinarith only [h₄])
  have hu : (2:ℝ)*annulus A θ ≤ A := by
    unfold annulus
    have hs := Nat.floor_le (by positivity : 0 ≤ A^(θ/2)/2)
    have hq := (Real.rpow_le_rpow_of_exponent_le h₁
      (show θ/2 ≤ 1 by linarith only [b.grid.fit.power_le])).trans_eq (Real.rpow_one A)
    linarith only [hs,hq]
  have hv : 2*A^D+1 ≤ A^D*A := by
    nlinarith only [one_le_pow₀ h₁ (n:=D),mul_le_mul_of_nonneg_left h₄ (pow_nonneg ha.le D)]
  have he : 4*A ≤ A^2 := by nlinarith only [h₄]
  have hy : A^(4*D+12) ≤ A^(4*(D+1)+11) := pow_le_pow_right₀ h₁ (by omega)
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_trans ?_ hy)
  refine (mul_le_mul (mul_le_mul hn (mul_le_mul (pow_le_pow_left₀ (by positivity) hv 4)
    (pow_le_pow_left₀ (by positivity) hu 4) (by positivity) (by positivity))
      (by positivity) (by positivity)) he (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add,mul_comm 4 D,pow_mul]
  ring

theorem hits_measured (k : ℕ) (X : Column) (i D : ℕ) (x : UnitTorus) :
    Measurable (b.hitSum k X i D x) := by
  let V := (b.terminalMotion k X).perturb
  let Z (p) (q : (ℕ → Ω) × UnitTorus) := V.term q.2 p q.1
  have hm (p) : StronglyMeasurable (Z p) :=
    measured_term W (b.terminalMotion k X).measures (((pairs₀) k).stencil (last)) p
  have he : StronglyMeasurable (fun q : (ℕ → Ω) × UnitTorus =>
      ∑ p ∈ b.batch k i, b.hits D x q.2 p * ‖Z p q‖) := by
    exact Finset.stronglyMeasurable_sum _ fun p _ =>
      ((b.hits_meas D x p).comp measurable_snd).stronglyMeasurable.mul (hm p).norm
  exact he.integral_prod_right'.measurable

private theorem upper_cell {I : Type} (S : Finset I) (F : I → ℝ) :
    ∃ ρ : ℝ, ∀ e ∈ S, F e ≤ ρ := by
  obtain ⟨ρ,hρ⟩ := (S.finite_toSet.image F).bddAbove
  exact ⟨ρ,fun e he => hρ (Set.mem_image_of_mem F he)⟩


/-- Only cells carrying a hit enter this sum. Its coefficients are normalized
by their actual constant-direction calibration. -/
theorem hits_bound (k : ℕ) (X : Column) (i : ℕ) (x : UnitTorus)
    (hA : Price A (D+1) 16) (hr : 1 ≤ θ*Real.log A)
    (hp : ∀ j < k, 1/(4*A) ≤ |(s.flat_shot b.grid j).denominator h|)
    (hh : 0 ≤ H)
    (hb : ∀ j ∈ Set.Ico i k, ∀ t, Bound ν₀ 128 ((b.terminalWalk X k j).read t) H) :
    Bound ν₀ 128 (b.hitSum k X i D x) (A^(4*D+19)*H+2*Real.exp (-(16:ℝ)*A)) := by
  let V := b.terminalMotion k X
  let G := FlatTape.sampleRows b.grid (b.terminalWalk X k)
  obtain ⟨ρ,hρ⟩ := upper_cell (b.batch k i) (fun e => ((pairs₀) k).radius e.1)
  have h₄ : 4 ≤ A := by linarith only [s.large]
  have hc := b.hit_weight hr hp i D x
  have he := gated_cells (W:=W) (ρ:=ρ) (h.channels (last)) G ((pairs₀) k)
    (b.batch k i) (Finset.filter_subset _ _) (b.hits D x) (b.hits_meas D x)
    (V.offset : Measure UnitTorus) (show 2 ≤ A^2 by nlinarith only [h₄])
    (Real.exp_pos (-(16:ℝ)*A)) hh (Real.exp_pos (10*A)).le
    (le_refl (0:ℝ)) hc (by
      intro t e he _
      have hm : Measurable (G.G e.1 t) := (G.measured e.1).comp measurable_prodMk_left
      have hu : Bound ν₀ 256 (G.G e.1 t) (Real.exp (10*A)) :=
        (Bound.constant (μ:=ν₀) (p:=256) (x:=Real.exp (10*A))
          (Real.norm_of_nonneg (Real.exp_pos _).le).le).major hm.aestronglyMeasurable
          (.of_forall fun z => by
            rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact G.bound e.1 t z)
      have hi := Finset.mem_filter.mp he
      have hj := (FlatTape.pair_before b.grid b.ready h k e hi.1).1
      exact small_cell _ G ((pairs₀) k) e.1 t (hρ e he)
        (hb _ ⟨hi.2,hj⟩ (place e.1 t)) hu (le_refl _))
  have hg := he.mono (pair_price h₄ hh (4*(D+1)+11))
    (pair_price h₄ (Real.exp_pos _).le (4*(D+1)+11)) (hA (le_refl _)) le_rfl
  refine (hg.bound (by decide) (b.hits_measured k X i D x)).mono ?_
  rw [show 4*(D+1)+11+4 = 4*D+19 by omega]
  simp only [mul_zero,zero_add,two_mul,add_assoc,le_refl]

theorem paid_hits (k : ℕ) (X : Column) (i : ℕ) (x : UnitTorus)
    (hA : Price A (D+1) 16) (hr : 1 ≤ θ*Real.log A)
    (hp : ∀ j < k, 1/(4*A) ≤ |(s.flat_shot b.grid j).denominator h|)
    (hu : Shot.factor A (r₀) w.2.1.2.1 X ≤ Real.exp (13*A)*H)
    (hq : ∀ j ∈ Set.Ico i k, ∀ u, Bound ((ν₀).restrict (h.safe ((level) j)))
      128 (b.terminalReading j X u) (A^o*H)) :
    Bound ν₀ 128 (fun z => Shot.factor A (r₀) w.2.1.2.1 X*b.hitSum k X i D x z)
      (A^(4*D+19+o+1)*H) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have h₄ : 4 ≤ A := by linarith only [s.large]
  have ha := s.pos
  have hh := nonneg_of_mul_nonneg_right (hc.le.trans hu) (Real.exp_pos _)
  have ht (j : ℕ) (hj : j ∈ Set.Ico i k) (t : UnitTorus) :
      Bound ν₀ 128 ((b.terminalWalk X k j).read t) (A^o*H/c) := by
    have hz := (hq j hj t).indicator (h.safe_meas (s.flat_shot b.grid j).bound)
    have hm : Measurable ((b.terminalWalk X k j).read t) :=
      (b.terminalWalk X k j).measured.comp (measurable_const.prodMk measurable_id)
    refine (hz.weighted (by positivity : 0 ≤ c⁻¹) hm.aestronglyMeasurable ?_).mono
      (le_of_eq (inv_mul_eq_div _ _))
    filter_upwards [b.terminal_row_formula X hj.2] with z hq
    rw [hq t,Real.norm_eq_abs]
    by_cases h' : z ∈ b.good
    · rw [indicator_of_mem h',indicator_of_mem (b.safe j h')]
      refine (Shot.trim_self _ _).trans ?_
      rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),inv_mul_eq_div,Real.norm_eq_abs]
    rw [indicator_of_not_mem h',abs_zero]
    positivity
  have hv := (b.hits_bound k X i x hA hr hp (by positivity : 0 ≤ A^o*H/c) ht).scale c
  rw [Real.norm_of_nonneg hc.le] at hv
  refine hv.mono ?_
  let Z := A^((4*D+19)+o)*H
  have he : c * (A^(4*D+19)*(A^o*H/c)) = Z := by
    unfold Z
    rw [pow_add A (4*D+19) o]
    field_simp
    ring
  have hZ : H ≤ Z :=
    le_mul_of_one_le_left hh (one_le_pow₀ (by linarith))
  have hs : c * Real.exp (-(16:ℝ)*A) ≤ H := by
    refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
    rw [mul_right_comm,←Real.exp_add]
    exact mul_le_of_le_one_left hh (Real.exp_le_one_iff.mpr (by linarith))
  rw [mul_add,he,pow_succ,mul_right_comm _ A]
  change Z+_ ≤ Z*A
  linarith only [hs,hZ,hh,mul_le_mul_of_nonneg_left h₄ (hh.trans hZ)]


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

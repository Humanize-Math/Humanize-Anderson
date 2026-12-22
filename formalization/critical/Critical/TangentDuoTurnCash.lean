import Critical.TangentDuoTurnPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnCashFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance turnCashSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance turnCashBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h
local notation "rad" => b.grid.scale
local notation "front" => (level) (k+1)
local notation "before" => (level) k
local notation "openTime" => s.grid.t ((front)+1)
local notation "span" => 80+2+2*(4*turnSites n)


open PlatePulse
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "end₁" => (level) (j+1)
local notation "S₁" => h.safe (end₁)
local notation "k₀" => b.panelIndex j i
local notation "rk" => s.flat_shot b.grid k
local notation "time₁" => b.grid.atTime k
local notation "tube" => A^2*(rad k)


local notation "pay" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "vr" => forward (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "sold" => b.earlierMark k X (vr) (pay) (rk)




private def Poly (f : ℝ → ℝ) : Prop :=
  ∃ D : ℕ, ∀ᶠ A in atTop, |f A| ≤ A^D

private theorem poly_add {f g : ℝ → ℝ} (hf : Poly f) (hg : Poly g) :
    Poly (fun A => f A + g A) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨max i j + 1,?_⟩
  filter_upwards [hi,hj,eventually_ge_atTop (2:ℝ)] with A h₁ h₂ h₃
  have ha : 1 ≤ A := by linarith
  refine (abs_add_le _ _).trans ((add_le_add
    (h₁.trans (pow_le_pow_right₀ ha (le_max_left i j)))
    (h₂.trans (pow_le_pow_right₀ ha (le_max_right i j)))).trans ?_)
  rw [←two_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right h₃ (by positivity)

private theorem poly_mul {f g : ℝ → ℝ} (hf : Poly f) (hg : Poly g) :
    Poly (fun A => f A * g A) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨i+j,?_⟩
  filter_upwards [hi,hj] with A h₁ h₂
  rw [pow_add,abs_mul]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

private theorem poly_pow {f : ℝ → ℝ} (hf : Poly f) (n : ℕ) :
    Poly (fun A => f A ^ n) := by
  obtain ⟨i,hi⟩ := hf
  refine ⟨i*n,?_⟩
  filter_upwards [hi] with A h₁
  rw [pow_mul,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h₁ _

private theorem poly_val (n : ℕ) : Poly (fun A => A^n) := by
  refine ⟨n,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with A h
  exact (abs_of_nonneg (pow_nonneg h n)).le

private theorem poly_fix (c : ℝ) : Poly (fun _ => c) :=
  ⟨1,by simpa only [pow_one] using eventually_ge_atTop |c|⟩

theorem turn_growth (θ : ℝ) (o n : ℕ) :
    ∃ D : ℕ, ∀ᶠ A : ℝ in atTop,
      turnTotal A θ o n * A ≤ A^D ∧ A^D ≤ Real.exp A ∧ A^36 ≤ Real.exp A ∧ 4 ≤ A := by
  have h₀ : Poly (fun A => turnTravel A o n) :=
    poly_add (poly_val (ticket o n))
      (poly_add (poly_mul (poly_mul (poly_fix 2) (poly_val 3))
        (poly_mul (poly_fix 3) (poly_val (4*cutRadius o + 19)))) (poly_fix 1))
  have h₁ : Poly (fun A => turnCost A o n) :=
    poly_add (poly_mul (poly_val 12)
      (poly_add (poly_mul (poly_fix (2*(n:ℝ)+1)) h₀) (poly_fix 2))) (poly_fix 1)
  have h₂ : Poly (fun A => turnBack A θ o n) :=
    poly_mul (poly_pow h₁ (layers θ (46+o)+1)) (poly_val 13)
  have h₃ : Poly (fun A => turnTotal A θ o n) :=
    poly_add (poly_mul (poly_fix (2*(n:ℝ)+1)) (poly_mul h₀ h₂)) (poly_fix 1)
  obtain ⟨D,hD⟩ := poly_mul h₃ (poly_val 1)
  have h (d : ℕ) : ∀ᶠ A : ℝ in atTop, A^d ≤ Real.exp A := by
    filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑d) 1 zero_lt_one).eventually
      (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with A hA
    rw [Real.rpow_natCast,neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
      one_mul,one_mul] at hA
    exact hA
  refine ⟨D,?_⟩
  filter_upwards [hD,h D,h 36,eventually_ge_atTop (4:ℝ)] with A h₄ h₅ h₆ h₇
  rw [pow_one] at h₄
  exact ⟨(le_abs_self _).trans h₄,h₅,h₆,h₇⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem area_measurable {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    {Y : (ℕ → Ω) → ℂ} {a b₁ r : ℝ} (hY : Pieces W ρ 128 (fun z => ‖Y z‖) a b₁ r) :
    GreenPieces W μ ρ Y a b₁ r := by
  obtain ⟨Λ,m₀,π,Z,R,hZ,hz,hl,h₁,h₂,hR,ht⟩ := hY
  let T z := ∫ t, Z t z ∂(π : Measure Λ)
  let F := hR.measured.mk R
  have hF : Measurable F := hR.measured.stronglyMeasurable_mk.measurable
  have hT : Measurable T := hZ.stronglyMeasurable.integral_prod_left'.measurable
  have hR' : R =ᵐ[ν₀] F := hR.measured.ae_eq_mk
  refine ⟨fun z => T z + ‖F z‖,hT.add hF.norm,?_,?_⟩
  · refine ⟨Λ,m₀,π,Z,fun z => ‖R z‖,hZ,hz,hl,h₁,h₂,hR.norm,?_⟩
    filter_upwards [hR'] with z hz'
    have hpos : 0 ≤ T z := integral_nonneg fun t => hz t z
    rw [hz',Real.norm_of_nonneg (add_nonneg hpos (norm_nonneg _))]
  refine ae_mono hμ ?_
  filter_upwards [ht,hR'] with z hv hz'
  rw [norm_norm] at hv
  exact hv.trans ((add_le_add le_rfl ((le_abs_self _).trans_eq
    (congrArg (fun r : ℝ => |r|) hz'))).trans (le_abs_self _))


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turn_convert {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    {Y : (ℕ → Ω) → ℂ} {a U V₀ : ℝ} {D : ℕ}
    (hY : PlatePaid W ρ A c (H/a) U (fun z => a⁻¹*‖Y z‖))
    (ha : 0 < a) (hu : 0 ≤ U) (ha' : a ≤ V₀) (hH : H ≤ A*V₀)
    (hU : U*A ≤ A^D) (hD : A^D ≤ Real.exp A)
    (h₃ : A^36 ≤ Real.exp A) (hA : 4 ≤ A) :
    GreenPieces W μ ρ Y (A^D*V₀) (Real.exp ((c+17)*A)*V₀) ((A^36)⁻¹*V₀) := by
  have ht := ha.trans_le ha'
  have hu' : U ≤ Real.exp A :=
    (le_mul_of_one_le_right hu (by linarith only [hA] : 1 ≤ A)).trans (hU.trans hD)
  have he : a*U*Real.exp (-30*A) ≤ (A^36)⁻¹*V₀/2 := by
    refine le_div_iff₀ (by norm_num : (0:ℝ)<2) |>.mpr ?_
    have h₀ : 0 < A := by linarith
    have hc : 2 ≤ Real.exp A := by linarith only [hA,Real.add_one_le_exp A]
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul ha' hu' hu ht.le) (Real.exp_pos _).le)
      (by norm_num : (0:ℝ) ≤ 2)) h₃ (by positivity) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity :
      0 ≤ V₀*Real.exp A*Real.exp (-30*A))) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc V₀,←Real.exp_add,mul_assoc V₀,←Real.exp_add,mul_assoc V₀,←Real.exp_add]
    exact mul_le_of_le_one_right ht.le (Real.exp_le_one_iff.mpr (by linarith))
  have hl : a*U*(H/a) ≤ A^D*V₀ := by
    rw [show a*U*(H/a)=U*H by field_simp; ring]
    exact (mul_le_mul_of_nonneg_left hH hu).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hU ht.le))
  have hh : a*U*Real.exp ((c+16)*A) ≤ Real.exp ((c+17)*A)*V₀ := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul ha' hu' hu ht.le)
      (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,←Real.exp_add,show A+(c+16)*A=(c+17)*A by ring,mul_comm]
  have hm := Allowance.mono (hY.dilate ha.le) hl hh he he
  have hn : Allowance W ρ 128 (fun z => ‖Y z‖) (A^D*V₀) (Real.exp ((c+17)*A)*V₀)
      ((A^36)⁻¹*V₀/2) ((A^36)⁻¹*V₀/2) := by
    refine hm.major (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ha.le) (norm_nonneg _)),
      mul_inv_cancel_left₀ ha.ne']
  have hp := hn.pieces (by decide)
  rw [add_halves] at hp
  exact area_measurable hμ hp

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

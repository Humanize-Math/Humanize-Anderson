import PaperAlignment.EarlierUniClipMass

/-! Explicit monomial in the integer scale for the masses and cell counts, independent of the level and the observation position. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniClipPricesUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

open Alarm.OffBall Alarm.Selection
variable {κ G Y m₀ D δ ξ F c Z γ S U J₀ : ℝ} {w₀ z z' : ℕ → Ω} {H : Finset ℕ}
variable {b : UnitTorus} {d} {e}
local notation "jt" => s.grid.t (j+1)

variable {ω T E α C' : ℝ} {O' : EP}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
local notation "t₀" => s.grid.t (j+1)

variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {g : EarlierDrift}
variable {δ₀ C₀ K' : ℝ} {Y₁ Y₂ : EP → ℝ}

variable {b₀ : EarlierDrift} {B₀ : ℝ} {K₀ K₁ K₂ K₃ : PT → ℂ}

variable {D₀ D₁ D₂ D₃ D₄ J₁ C₁ γ₀ χ : ℝ} {E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "ξ₀" => Room.focusedExponent m

variable {rule : BriefRule q hσ} {P₀ : ℝ} {Y₆ : (ℕ → Ω) → ℝ}
local notation "Duo" => (PT → ℂ) × (PT → ℂ)

variable {D₅ : ℝ} {Λ Λ' Λ'' : Set (ℕ → Ω)}

def UniPolynomial (rule : BriefRule q hσ) (b₀ a g : EarlierDrift) (uσ : σ ≤ 1/100)
    (P B A : ℝ) (f j c : ℕ) :=
  let N := (⌊A⌋₊:ℝ)
  uniMass rule a uσ P A f ≤ N^c ∧ uniPairMass b₀ a g B A f ≤ N^c ∧
  2*(2*(A^(f+6)+2)+1)^4 ≤ N^c ∧ A^j ≤ N^c ∧ N^c ≤ A^c

theorem uni_polynomial (rule : BriefRule q hσ) (b₀ a g : EarlierDrift) (uσ : σ ≤ 1/100)
    (P B : ℝ) (f j : ℕ) :
    ∃ c : ℕ, ∀ᶠ A in atTop, UniPolynomial rule b₀ a g uσ P B A f j c := by
  have h₁ : JumpPoly fun _ A => uniMass rule a uσ P A f := by
    unfold uniMass briefUnit
    repeat' first | exact JumpPoly.const _ | apply JumpPoly.powA | apply JumpPoly.mul | apply JumpPoly.add
  have h₂ : JumpPoly fun _ A => uniPairMass b₀ a g B A f := by
    unfold uniPairMass uniWarmMass
    repeat' first | exact JumpPoly.const _ | apply JumpPoly.powA | apply JumpPoly.mul | apply JumpPoly.add
  have h₃ : JumpPoly fun _ A => 2*(2*(A^(f+6)+2)+1)^4 := by
    have hh : JumpPoly fun _ A => 2*(A^(f+6)+2)+1 := by
      repeat' first | exact JumpPoly.const _ | apply JumpPoly.powA | apply JumpPoly.mul | apply JumpPoly.add
    simp only [show ∀ x : ℝ, x^4 = (x*x)*(x*x) by intro x;ring]
    exact (JumpPoly.const _).mul ((hh.mul hh).mul (hh.mul hh))
  obtain ⟨c,hc⟩ := h₁.sup (h₂.sup (h₃.sup (JumpPoly.powA j)))
  refine ⟨2*c,?_⟩
  filter_upwards [hc,eventually_ge_atTop (10:ℝ)] with A hc ha
  have hA := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hc A le_rfl))
  have hs := scale_floor ha
  have h₄ : A^c ≤ (⌊A⌋₊:ℝ)^(2*c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith only [ha]) hs.2 _
  have hb := max_le_iff.mp (hA.trans h₄)
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp hb.2
  exact ⟨hb.1,h₅,(max_le_iff.mp h₆).1,(max_le_iff.mp h₆).2,
    pow_le_pow_left₀ (by positivity) (Nat.floor_le (by linarith only [ha])) _⟩

def UniCompact (d : Board s w N θ M) (hi : i ≤ endIndex) (c : ℕ)
    (K K' : PT → ℂ) (W₀ : PT → ℝ) (E : ℝ) :=
  let tile := (Seed.cover (d.fit.pos hi)).some
  Integrable K ν₂ ∧ Integrable K' ν₂ ∧ Integrable W₀ ν₂ ∧
    (∫ u, W₀ u ∂ν₂) ≤ (n₀)^c ∧
    (∀ u, ‖K u‖ ≤ W₀ u ∧ ‖K' u‖ ≤ W₀ u ∧ ‖K u-K' u‖ ≤ E*W₀ u) ∧
    ∃ I J : Finset (Fin tile.n), (I.card:ℝ) ≤ (n₀)^c ∧ (J.card:ℝ) ≤ (n₀)^c ∧
      ∀ u, K u ≠ 0 ∨ K' u ≠ 0 → tile.label u.1 ∈ I ∧ tile.label u.2 ∈ J

theorem uni_compact {hi : i ≤ endIndex} {e : s.Shot y} {V : PT → ℝ} {c : ℕ}
    {Z₀ Z₁ Z₂ Z₃ Z₄ : ℝ}
    (h : d.BriefLocalAt hi e X uσ rule a n f P₀ p v Z₀ Z₁ Z₂ Z₃ Z₄)
    (h₁ : Integrable K₀ ν₂) (h₂ : Integrable K₁ ν₂)
    (h₃ : Integrable V ν₂) (h₄ : (∫ u, V u ∂ν₂) ≤ (n₀)^c)
    (h₅ : ∀ u, ‖K₀ u‖ ≤ V u ∧ ‖K₁ u‖ ≤ V u ∧ ‖K₀ u-K₁ u‖ ≤ E*V u)
    (h₆ : ∀ u, K₀ u ≠ 0 ∨ K₁ u ≠ 0 → u ∈ uniBox A (Real.exp y) p)
    (hc : 2*(2*(A^(f+6)+2)+1)^4 ≤ (n₀)^c) :
    d.UniCompact hi c K₀ K₁ V E := by
  classical
  obtain ⟨_,hs,_⟩ := h
  obtain ⟨I,J,hI,hJ,hp⟩ := hs p (by simp)
  obtain ⟨I',J',hI',hJ',hp'⟩ := hs (p.2,p.2) (by simp)
  let tile := (Seed.cover (d.fit.pos hi)).some
  have hu (I I' : Finset (Fin tile.n)) (h : (I.card:ℝ) ≤ (2*(A^(f+6)+2)+1)^4)
      (h' : (I'.card:ℝ) ≤ (2*(A^(f+6)+2)+1)^4) : ((I ∪ I').card:ℝ) ≤ (n₀)^c := by
    have hm : ((I ∪ I').card:ℝ) ≤ I.card + (I'.card:ℝ) := by exact_mod_cast Finset.card_union_le I I'
    linarith only [hm,h,h',hc]
  refine ⟨h₁,h₂,h₃,h₄,h₅,I ∪ I',J ∪ J',hu I I' hI hI',hu J J' hJ hJ',?_⟩
  intro u hz
  rcases h₆ u hz with hz | hz
  · exact ⟨Finset.mem_union.mpr (.inl (hp u hz).1),Finset.mem_union.mpr (.inl (hp u hz).2)⟩
  exact ⟨Finset.mem_union.mpr (.inr (hp' u hz).1),Finset.mem_union.mpr (.inr (hp' u hz).2)⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end
import Critical.ShortTail
import Critical.ShortChanges
import Critical.ShortMiddle
import Critical.ShortVector
import Critical.ShortOutside
import Critical.ShortBlock
import Critical.ShortDeterministic
import Critical.ShortProfileNorm

/-!
From a single weighted input, restrictions of the two kernels and
the absence of nearby changes, construct the localized quadratic
estimate. No separate heat splittings or bounds on them are inputs.
-/
noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 160000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))
  (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "δ₀" => Real.exp (-(b.β*N))


local notation "Q₀" => HeatVectors.quarter w z

structure Enough (δ K : ℝ) : Prop where
  large : 4 ≤ K
  gap : 4/(10*δ) ≤ K
  field : 25*(1/(10*δ)+1) ≤ K
  test : Real.sqrt heatC ≤ K/2
  input : 25*(1/(10*δ)+1)*(Real.exp 1*Real.sqrt HeatVectors.traceC) ≤ K/2

theorem Enough.exists_ge (δ k : ℝ) : ∃ K : ℝ, k ≤ K ∧ Enough δ K := by
  let L := 25*(1/(10*δ)+1)
  let A := Real.sqrt heatC
  let B := L*(Real.exp 1*Real.sqrt HeatVectors.traceC)
  let K := max k (max 4 (max (4/(10*δ)) (max L (max (2*A) (2*B)))))
  refine ⟨K,le_max_left _ _,?_⟩
  have hh : max 4 (max (4/(10*δ)) (max L (max (2*A) (2*B)))) ≤ K := le_max_right _ _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₄
  obtain ⟨h₇,h₈⟩ := max_le_iff.mp h₆
  exact ⟨h₁,h₃,h₅,show A ≤ K/2 by linarith only [h₇],show B ≤ K/2 by linarith only [h₈]⟩

private theorem input_lemma {Q V : UnitTorusOperator} {v u : UnitTorusL2} {c K L : ℝ}
    (h : Q u = v) (hv : ‖Q*V*Q‖ ≤ c) (hu : ‖u‖ ≤ L)
    (hk : c*L ≤ K/2) : ‖Q (V v)‖ ≤ K/2 := by
  rw [← h]
  exact ((Q*V*Q).le_opNorm u).trans ((mul_le_mul hv hu (norm_nonneg u)
    ((norm_nonneg _).trans hv)).trans hk)

theorem fixed_input {K : ℝ} (ha : reference b.p = HeatVectors.a z)
    (hk : Enough b.layers.δ K) (ω : Ω × ℝ) :
    ‖Q₀ ((d₀).V ω (d₀).ψ)‖ ≤ K/2 :=
  input_lemma (V := (d₀).V ω) (HeatVectors.restore_profile hw z h₁)
    (y.sandwich_size hw h₁ z ha ω) (HeatVectors.preProfile_bound hw h₁ z) hk.input

def Rows (X Y C : UnitTorusOperator) (N K : ℝ) : Prop :=
  ‖X-X*C‖ ≤ outside N K ∧ ‖Y-C*Y‖ ≤ outside N K

def LocalBounds (ω : Ω × ℝ) (u : UnitTorusL2) (K : ℝ) : Prop :=
  ∃ B C : UnitTorusOperator, ‖B‖ ≤ 1 ∧
    Nonempty (Block (Sides.T Q₀ B) ((d₀).R ω) (y'.upper ω) N K) ∧
    Nonempty (Middle C (Q₀*(d₀).V ω*Q₀) N K) ∧
    Rows (Lhs (w := w) y' hw z ω B) (Rhs b hw z B) C N K ∧
    Nonempty (y.Changes y' hw h₁ z ω (Sides.T Q₀ B) K) ∧
    Nonempty (y.Tail hw h₁ z ω B u K) ∧ Nonempty (y.Defect hw h₁ z ω K)

variable {y y' hw h₁ z} {ω : Ω × ℝ} {K : ℝ} {ν : Measure UnitTorus}
  {μ : Measure (Ω × ℝ)} (p : PointInput μ ν N K)
  (v : y.Vector hw h₁ z ω (p.size ω))

theorem LocalBounds.localize (l : y.LocalBounds y' hw h₁ z ω v.u K)
    (ha : reference b.p = HeatVectors.a z) (hk : Enough b.layers.δ K)
    (hp : Paid N K b.layers.δ w δ₀) : Nonempty (y.Localized y' hw h₁ z ω K (p.F ω)) := by
  obtain ⟨B,C,hb,⟨block⟩,⟨middle⟩,⟨hl,hr⟩,⟨ch⟩,⟨t⟩,⟨defect⟩⟩ := l
  have hx := lhs_norm (w := w) y' hw z ω B hb hk.large hk.gap
  have hy := rhs_norm (b := b) hw z B hb hk.large
  have hv := (y.sandwich_size hw h₁ z ha ω).trans hk.field
  have hf := y.fixed_input hw h₁ z ha hk ω
  have hn := zero_lt_one.trans_le b.param.hn
  exact ⟨Localized.mk (y := y) (y' := y') (hw := hw) (h₁ := h₁) (z := z)
    (ω := ω) (K := K) (F := p.F ω) (Sides.T Q₀ B) Q₀ C (Lhs (w := w) y' hw z ω B)
    (Rhs b hw z B) v.u (y.left_eq y' hw h₁ z ω B ha)
    (y.right_eq hw h₁ z B ha) hx hy (block.bound hn)
    (middle.middle hn.le ((norm_nonneg _).trans hv))
    (tails (C := C) b.param.hn hk.large hx hy hv hl hr) ch.bound
    (Vector.norm p v) (t.truncate hf hk.large hk.gap hp)
    (initial_bound (y := y) (ω := ω) hf hk.test) (defect.bound ha)⟩

end Critical.ShortTest.ShortAt

import PaperAlignment.EarlierUniTandem
import PaperAlignment.EarlierUniChain

/-! Comparison with a common polynomial-scale input weight, no exponential coefficient on the input tensor difference. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierUniFundsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2900000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
open RealAxis.HeatSymbol
open Board Tangent Tangent.Even Tangent.Even.Pieces Shot.Thermal
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "U₀" => UnitTorusL2
variable {i : ℕ} {u : ℝ} {x : UnitTorus} {z z' : ℕ → Ω}
variable {L κ γ R α : ℝ} {f : U₀}


variable {h} {hj : j < s.grid.k} {hi : i ≤ s.grid.k} {hu : u ∈ s.grid.arc i}
  {a b : UnitTorus} {σ r S Z δ E m₀ : ℝ} {T T' : Op}

theorem EarlierFocusedPrice.uni_twin
    (p : h.EarlierFocusedPrice hj hi hu a f z z' L κ γ δ)
    (ht : (τ) ≤ r^2) (hr : Real.sqrt (τ) ≤ r) (hs : r ≤ S)
    (hk : 0 < κ) (hσ : 0 < σ) (ha : dist a x ≤ S)
    (hE : 0 < E) (hd : δ ≤ E) (hE' : E ≤ 1)
    (hZ : let q := h.contact hi hu
      let W := Real.exp (2*κ)*(focusRms q.positive T σ x S κ + focusRms q.positive T' σ x S κ)
      let D := Real.exp (2*κ)*focusRms q.positive (T-T') σ x S κ/E
      3*focusUnit (r^2) q.S A L κ γ σ (W+D) (q.S*(‖T‖+‖T'‖)/E) ≤ Z) :
    ‖h.earlierFocusedOld hj hi hu z f T - h.earlierFocusedOld hj hi hu z' f T'‖ ≤ σ*((τ)*(Z*E)) ∧
    ‖h.earlierFocusedOld hj hi hu z' f T'‖ ≤ σ*((τ)*Z) := by
  let q := h.contact hi hu
  let V := fun U => focusRms q.positive U σ a (Real.sqrt (τ)) κ
  let W := Real.exp (2*κ)*(focusRms q.positive T σ x S κ + focusRms q.positive T' σ x S κ)
  let D := Real.exp (2*κ)*focusRms q.positive (T-T') σ x S κ/E
  let B₀ := q.S*(‖T‖+‖T'‖)/E
  have ht₀ := s.grid.pos (j+1)
  have h₀ (U : Op) : 0 ≤ V U := Real.sqrt_nonneg _
  have he (U : Op) : V U ≤ Real.exp (2*κ)*focusRms q.positive U σ x S κ := by
    simpa only [mul_one] using earlier_focus_center hk (Real.sqrt_pos.mpr ht₀)
      (hr.trans hs) (ha.trans_eq (one_mul S).symm) q.positive U σ
  have he₁ : V T+V T' ≤ W := (add_le_add (he _) (he _)).trans_eq (mul_add _ _ _).symm
  have hW := (add_nonneg (h₀ T) (h₀ T')).trans he₁
  have hD₁ : V (T-T') ≤ D*E := by
    unfold D
    rw [div_mul_cancel₀ _ hE.ne']
    exact he (T-T')
  have hD := nonneg_of_mul_nonneg_left ((h₀ _).trans hD₁) hE
  have hB : 0 ≤ B₀ := div_nonneg (mul_nonneg q.positive.le (by positivity)) hE.le
  have hB₀ : q.S*(‖T‖+‖T'‖) = B₀*E := (div_mul_cancel₀ _ hE.ne').symm
  have hp := focusUnit_nn (A:=A) (κ:=κ) (L:=L) (γ:=γ)
    (ht₀.trans_le ht) q.positive hσ (add_nonneg hW hD) hB
  have hq := (le_mul_of_one_le_left hp (by norm_num : (1:ℝ) ≤ 3)).trans hZ
  constructor
  · refine ((p hσ).2.2 T T').trans (focusUnit_pair ht₀ ht q.positive hσ
      (add_nonneg hW hD) hB ?_ ?_ ?_ ?_ hE.le hZ)
    · exact (mul_le_mul_of_nonneg_left hd (h₀ T)).trans
        (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (h₀ T')).trans
          (he₁.trans (le_add_of_nonneg_right hD))) hE.le)
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg T')) q.positive.le).trans_eq hB₀
    · exact hD₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hW) hE.le)
    · exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) q.positive.le).trans_eq hB₀
  refine ((p hσ).2.1 T').trans (focusUnit_bound ht₀ ht q.positive hσ
    (add_nonneg hW hD) hB ?_ ?_ hq)
  · exact (le_add_of_nonneg_left (h₀ T)).trans (he₁.trans (le_add_of_nonneg_right hD))
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg T)) q.positive.le).trans
    (hB₀.trans_le (mul_le_of_le_one_right hB hE'))

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRelativeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def uniRelative (d : Board s w N θ M) (hi : i ≤ endIndex) (O O' : EP)
    (x : UnitTorus) (r L κ γ E : ℝ) :=
  let T := O.1
  let T' := O'.1
  let a := d.site hi
  let S := A^3*r
  let W := Real.exp (2*κ)*(focusRms a.positive T 1 x S κ + focusRms a.positive T' 1 x S κ)
  let D := Real.exp (2*κ)*focusRms a.positive (T-T') 1 x S κ/E
  3*focusUnit (r^2) a.S A L κ γ 1 (W+D) (a.S*(‖T‖+‖T'‖)/E)

include e in
theorem uni_relative {hi : i ≤ endIndex} {O O' : EP}
    (hA : 1 ≤ A) (hb : dist b x ≤ U/960) (hT : T ≤ U/960) (hS : T ≤ A^3*Real.exp y)
    (hδ : 0 ≤ δ) (hκ : 0 < κ) (hE : 0 < E) (hd : α ≤ E) (hE' : E ≤ 1)
    (h : d.room.self_of_nhds.EarlierFocusedWindow (obs) b z z' U K C δ (C'*Real.exp (-ω)))
    (hj : j < s.grid.firstFace y)
    (hp : ∀ a : UnitTorus, dist a x ≤ A^3*Real.exp y → dist a x ≤ U/960 →
      d.EarlierActivePrices hi j a z z' L κ γ α)
    (h₁ : d.uniTail i z (δ/2) ξ j O ≤ Z*E)
    (h₂ : d.uniTail i z' (δ/2) ξ j O' ≤ Z*E)
    (h₃ : d.uniRelative hi O O' x (Real.exp y) L κ γ E ≤ Z) :
    d.UniTandem hi O O' x z z' T (A^2*Real.exp y) (max C C') δ Z ξ E ω j := by
  have ht := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht
  have hτ := (s.grid.increasing hj e.bound).trans ht
  have hr := Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hτ⟩
  obtain ⟨h₄,h₅⟩ := uni_tail_parts (hj.trans_le e.bound) (by positivity : 0 ≤ δ/2) hr h₁
  obtain ⟨h₆,h₇⟩ := uni_tail_parts (hj.trans_le e.bound) (by positivity : 0 ≤ δ/2) hr h₂
  refine ⟨h₄,h₆,h₅,h₇,?_⟩
  intro hj₁ a ha l f g old
  have ha' : dist a b ≤ U/480 := by
    linarith only [dist_triangle a x b,ha,hT,hb,dist_comm b x]
  obtain ⟨_,hg,hg',hg''⟩ := h j hj hj₁ a (by linarith only [ha',dist_nonneg (x:=a) (y:=b)]) l
  have hg₀ := mul_le_mul_of_nonneg_left (le_max_left C C') (s.grid.pos (j+1)).le
  have hu : d.room.self_of_nhds.EarlierFocusedPrice hj₁
      (s.scheduled d.fit d.small hi).bound (s.scheduled d.fit d.small hi).arc
      a f z z' L κ γ α := by
    intro σ hσ
    exact hp a (ha.trans hS) (ha.trans hT) hj₁ l hσ
  have hs := le_mul_of_one_le_left (Real.exp_pos y).le (one_le_pow₀ hA (n:=3))
  refine ⟨hg.enlarge hg₀,hg'.enlarge hg₀,?_,hu.uni_twin (T:=O.1) (T':=O'.1) hτ hr hs hκ
    (by norm_num : (0:ℝ) < 1) (ha.trans hS)
    hE hd hE' h₃⟩
  rw [mul_one,mul_assoc]
  exact hg''.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (Real.exp_pos _).le) (s.grid.pos _).le)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
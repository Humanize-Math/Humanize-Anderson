import Critical.TransitSensorWindow
import Critical.TransitHeatReading
 
noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body RealAxis
open Method Method.Vary Method.Vary.Gauge Method.Vary.Gauge.Shot
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedReadingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
namespace Reference
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ} (h : s.Room w)
    (hj : j < s.grid.k) (z : ℕ → Ω) {a : HeatSymbol} (ha : Above h.symbol a)
    (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2)

local notation "t₀" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "c₀" => h.frozenFace hj

variable {i : ℕ} (hi : i < s.grid.k) {x : UnitTorus} {R C D₀ κ ε F J₀ : ℝ}
local notation "d₀" => h.frozenFace hi
local notation "t₁" => s.grid.t (i+1)
local notation "h₈" => Shot.Backheat.double_pos (s.grid.pos (i+1))
local notation "h₁₆" => Shot.warm_pos (s.grid.pos (i+1))

open Shot.Backheat

open Room
open scoped ContinuousMap

/-- Only the updates reaching the enlarged test ball contribute to a finite patch. -/
def Active (s : Gauge W φ m B A) (Q : ℕ → C(UnitTorus,ℝ)) (x : UnitTorus) (R : ℝ)
    (i j : ℕ) (M : ℕ → ℝ) : Prop :=
  ∀ l ∈ Finset.Ico i j, 0 ≤ M l ∧
    ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (l+1))/10 → |Q l y| ≤ M l

variable {Q : ℕ → C(UnitTorus,ℝ)}
theorem mask_patch {M : ℕ → ℝ} (hm : Active s Q x R i j M)
    {f : UnitTorusDomain} (hf : Screen.Supported f (testing R x)) :
    ‖(∑ l ∈ Finset.Ico i j, s.update l (Q l)) (f:UnitTorusL2)‖ ≤
      payment s i j M * ‖(f:UnitTorusL2)‖ := by
  rw [ContinuousLinearMap.sum_apply,payment,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  exact patch_update s l _ hf (hm l hl).1 (hm l hl).2

theorem patch_bound {M : ℕ → ℝ} (hm : Active s Q x R i j M)
    {f : UnitTorusDomain} (hf : Screen.Supported f (testing R x)) {g : UnitTorusL2}
    {F E : ℝ} (hg : ‖g‖ ≤ F) (hr : ‖g-(f:UnitTorusL2)‖ ≤ E)
    {T : UnitTorusOperator} (ht : T = ∑ l ∈ Finset.Ico i j, s.update l (Q l)) :
    ‖T g‖ ≤ ‖T‖*E + payment s i j M * (F+E) := by
  have ha : 0 ≤ payment s i j M := Finset.sum_nonneg fun l hl => mul_nonneg
    (div_nonneg q.setup.nonneg (s.grid.pos _).le) (hm l hl).1
  have he : ‖(f:UnitTorusL2)‖ ≤ F+E := by
    have he := (norm_sub_le g (g-(f:UnitTorusL2))).trans (add_le_add hg hr)
    rwa [sub_sub_cancel] at he
  have heq : T g = T (g-(f:UnitTorusL2)) + T (f:UnitTorusL2) := by
    rw [map_sub,sub_add_cancel]
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add (((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hr (norm_nonneg _)))) ?_)
  rw [ht]
  exact (mask_patch hm hf).trans (mul_le_mul_of_nonneg_left he ha)


variable (V : ℕ → UnitTorusOperator)
local notation "γ" => 10*q.setup.δ
/-- The window center can be fixed in advance of the noise sample.
The test center need only lie sufficiently far inside that window. -/
theorem inserted_window {C ε R H P₀ κ E L b K : ℝ} {x y : UnitTorus} {n : ℕ}
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (ha : Above h.symbol (matrixHeat G hG))
    (hc : HeatControl P₀ κ) (hd : 0 ≤ P₀)
    (ht : Real.sqrt t₀ ≤ 1) (hp : 2*Real.pi*Real.sqrt t₀ ≤ 1)
    (hij : i ≤ j) (hR : Real.sqrt t₀ ≤ R) (hb : 0 ≤ b)
    (hl : m.Localized (Real.sqrt t₀) b K) (he : 0 ≤ ε)
    (hv : h.FrozenVacant z x R (t₁/8) i j) (hn : 0 < n)
    (hf : ∀ a, Prefilter (h₈) C 0 ((m.probes (Real.sqrt t₀)).p a x))
    (hr : ∀ a, Local.Ritz (matrixHeat G hG) (h.frozenLayer j z) t₀ ε (testing R x)
        Set.univ ((m.probes (Real.sqrt t₀)).p a x))
    (hy : 24*R + dist x y ≤ H) (hL : h.compactPrice hj hi C ≤ L)
    (hE : Backheat.total (t₁/16) (4*R) n (h.compactPrice hj hi C) (h.warmLoss hj (i := i) C ε)
      (expense h hj z hi (matrixHeat G hG) R P₀ κ ε C b K) ≤ E)
    {M : ℕ → ℝ} (hm : Active s Q x R i j M)
    (hu : V j-V i = ∑ l ∈ Finset.Ico i j, s.update l (Q l)) :
    let T := sandwich (d₀) z v.2.1 (V i)
    let Y := Real.sqrt (localEnergy (h₁₆) T y H)
    let F := columnSize (c₀) C
    let Δ := t₀*Real.sqrt (ε/γ)
    ‖tested h hj z ha v (V j) x‖ ≤ ((d₀).base^2*
      (Y*L^2 + ‖T‖*(E*(2*L+E))) + F*(‖V j-V i‖*Δ + payment s i j M*(F+Δ)))/t₀ := by
  intro T Y F Δ
  have hH : 0 < H := by
    have := (Real.sqrt_pos.mpr (s.grid.pos _)).trans_le hR
    exact lt_of_lt_of_le (by positivity) hy
  have heq : (c₀).b.ref.D = (d₀).b.ref.D :=
    (h.frozen_stage_principal j).trans (h.frozen_stage_principal i).symm
  rw [pi_norm_le_iff_of_nonempty]
  intro a
  let f := (m.probes (Real.sqrt t₀)).p a x
  obtain ⟨h₁,h₂⟩ := recovered h hj z hi hG ha hc hd ht hp hij hR hb hl he hv a (hf a) (hr a) hn
  obtain ⟨u,h₃,h₄⟩ := approximation h hj z ha f he (hr a)
  rw [← adjusted_green h hj z ha f] at h₄
  have hh := patch_bound hm h₃ h₂ h₄ hu
  change ‖h.frozenInserted hj z v (V j) (adjusted h hj z ha f)‖ ≤ _
  rw [Real.norm_eq_abs,frozenInserted,abs_div,abs_of_pos (s.grid.pos _),abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_right
    (single_window (c₀) (d₀) z heq hH (h₁.extend hy hL hE) h₂ v.2.1 (V j) (V i) hh)
    (s.grid.pos _).le


end Reference
end Critical.Shield.Frozen

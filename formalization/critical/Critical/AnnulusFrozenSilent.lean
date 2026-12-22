import Critical.AnnulusFrozenLinear
import Critical.LocalMaskStep

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenSilentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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
local notation "H" => UnitTorusL2


variable {D : Op} {x y : UnitTorus} {R r : ℝ} {z : ℕ → Ω}

/-- A directional potential is invisible on a ball if all local quadratic
forms vanish. No differentiability of a selected optimizer is needed. -/
def Muted (D : Op) (x : UnitTorus) (R : ℝ) :=
  ∀ f : UnitTorusDomain, Screen.Supported f (testing R x) →
    ⟪D (f:H),(f:H)⟫_ℂ = 0

theorem Muted.shrink (hD : Muted D y R) (hr : dist x y + r ≤ R) :
    Muted D x r := by
  intro u hu
  apply hD
  filter_upwards [hu] with z hz
  intro he
  apply hz
  intro ha
  have h₀ : dist z x ≤ r := ha
  apply he
  change dist z y ≤ R
  linarith only [dist_triangle z x y,h₀,hr]

theorem muted_vector (hj : j < s.grid.k) (z : ℕ → Ω)
    (hu : Muted D x (m.C*(⌊A⌋₊:ℝ)*Real.sqrt τ)) :
    h.frozenVectorRate j z 0 D x = 0 := by
  funext i
  let S := testing (m.C*(⌊A⌋₊:ℝ)*Real.sqrt τ) x
  let p := (m.probes (Real.sqrt τ)).p i x
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have hg : Screen.Lower (decisionMatrix) (Screen.form (h.frozenLayer j z)) τ (δ₀) :=
    h.frozen_sensor hj (restore W z)
  let f := (Local.maximizing S p ht hc hg).choose
  have hf : Local.Maximizing (decisionMatrix) (h.frozenLayer j z) τ S p f :=
    (Local.maximizing S p ht hc hg).choose_spec
  have he (f : UnitTorusDomain) : kineticJet (0:State) f = 0 := by
    have hh := kineticJet_bound (0:State) f
    have hv : Trajectory.Body.kinetic (0:State) = 0 := rfl
    rw [hv,norm_zero,mul_zero,zero_mul] at hh
    exact norm_le_zero_iff.mp hh
  have hh : (fun n => -Screen.form (insertion 0 D) (f n)) = fun _ => 0 := by
    funext n
    simp only [Frozen.Reference.insertion,Screen.form,LinearMap.add_apply,LinearMap.comp_apply,
      Submodule.subtype_apply,ContinuousLinearMap.coe_coe,Prod.fst_zero,Prod.snd_zero,
      he,zero_add,hu _ (hf.1 n),Complex.zero_re,neg_zero]
  change Frozen.Reference.slope h (decisionMatrix) j z 0 D S p = 0
  unfold Frozen.Reference.slope Local.derivative
  rw [dif_pos (And.intro ht (And.intro hc hg))]
  change limUnder atTop (fun n => -Screen.form (insertion 0 D) (f n)) / τ = 0
  rw [hh,tendsto_const_nhds.limUnder_eq,zero_div]

theorem muted_rate (hj : j < s.grid.k) (z : ℕ → Ω) (hn : 1 ≤ (⌊A⌋₊ : ℝ))
    (hu : Muted D x (R + m.reach ⌊A⌋₊ (Real.sqrt τ))) (hy : dist y x ≤ R+Real.sqrt τ) :
    h.frozenRate j z 0 D y = 0 := by
  have hb := (m.room hn (Real.sqrt_pos.mpr (s.grid.pos (j+1)))).2
  have ht : ∀ b, dist b y ≤ Real.sqrt τ → ‖h.frozenVectorRate j z 0 D b‖ ≤ 0 := by
    intro b hb'
    exact norm_le_zero_iff.mpr (h.muted_vector hj z
      (hu.shrink (by linarith only [hb,hb',hy,dist_triangle b y x])))
  have hl := h.frozen_local_sensor (j:=j) z 0 D le_rfl y ht
  rw [mul_zero] at hl
  exact abs_nonpos_iff.mp hl

end Room
end Gauge
end Critical.Shield.Method.Vary

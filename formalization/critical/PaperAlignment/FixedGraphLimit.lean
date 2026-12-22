import PaperAlignment.FixedGraph

/-! Continuity of the input vector for both readings. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

local notation "Pair" => Input × State
local notation "j₀" => g.grid.firstFace y
open Tangent
variable {x₁ : State}

theorem screen_limit {a : ℕ → State} (h₀ : ‖kinetic x₀‖ ≤ 1/8)
    (ht : Tendsto a atTop (𝓝 x₀)) (hh : ∀ᶠ n in atTop, ‖kinetic (a n)‖ ≤ 1/8) :
    Tendsto (fun n => screen t₀ (kinetic (a n))) atTop (𝓝 (screen t₀ (kinetic x₀))) := by
  have hc : Continuous (fun x : State => kinetic x) := by fun_prop
  have hu := ((((hc.continuousAt.tendsto.comp ht).sub
    (tendsto_const_nhds (x:=kinetic x₀))).norm).const_mul 128).div_const t₀
  simp only [sub_self,norm_zero,mul_zero,zero_div] at hu
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hu)
  filter_upwards [hh] with n hn
  rw [screen_as_corr hn,screen_as_corr h₀]
  apply Reset.matrix_measurement _ _ (Mass.pos y) (norm_nonneg _)
  intro i j
  rw [G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
  exact norm_le_pi_norm (kinetic (a n)-kinetic x₀) _

theorem ref_continuity (k : Grid 4) (hx : ‖kinetic x₀‖ ≤ 1/8) :
    ContinuousAt (fun x : State => refSum t₀ (kinetic x) k) x₀ := by
  have hh : ContinuousAt (fun x : State => refSymbol (kinetic x) k) x₀ := by
    unfold refSymbol matrixSymbol matrixForm
    simp only [G,Matrix.of_apply]
    fun_prop
  have ht := (corrSlope_deriv (f:=fun a : ℝ => a) (s:=refSymbol (kinetic x₀) k)
    (Mass.pos y) (refSymbol_pos hx k) (hasDerivAt_id' _)).continuousAt
  exact hh.add (ht.tendsto.comp hh.tendsto)

open Classical in
def graphVector (z : ℕ → Ω) (k : Grid 4) (a : Pair) : UnitTorusDomain :=
  if f : g.Room a.1 ∧ Allows β a.1 a.2 then p.testVector f.1 f.2 k z else 0

theorem graphVector_eq (z : ℕ → Ω) (k : Grid 4) :
    p.graphVector z k (w,x₀) = p.testVector h hx₀ k z := by
  rw [graphVector,dif_pos (show g.Room w ∧ Allows β w x₀ from ⟨h,hx₀⟩)]

theorem graph_limit (z : ℕ → Ω) (k : Grid 4) {a : ℕ → Pair}
    (ht : Tendsto a atTop (𝓝 (w,x₀)))
    (hw : ∀ᶠ n in atTop, g.Room (a n).1 ∧ Allows β (a n).1 (a n).2)
    (hv : Tendsto (fun n => g.potentialAt j₀ (a n).1 z) atTop (𝓝 (g.potentialAt j₀ w z)))
    (v : State) :
    Tendsto (fun n => (p.graphVector z k (a n) : UnitTorusL2)) atTop
      (𝓝 (p.testVector h hx₀ k z : UnitTorusL2)) ∧
    Tendsto (fun n => kineticJet v (p.graphVector z k (a n))) atTop
      (𝓝 (kineticJet v (p.testVector h hx₀ k z))) := by
  let f := p.testVector h hx₀ k z
  let S := screen t₀ (kinetic x₀)
  let r (n : ℕ) := 4*dist (a n).1 w*‖torusFreeGenerator 1 f‖ +
      ‖g.potentialAt j₀ (a n).1 z-g.potentialAt j₀ w z‖ * ‖(f:UnitTorusL2)‖ +
      ‖screen t₀ (kinetic (a n).2)-S‖ * ‖(f:UnitTorusL2)‖
  have ht₁ : Tendsto (fun n => (a n).1) atTop (𝓝 w) := (continuous_fst.tendsto _).comp ht
  have ht₂ : Tendsto (fun n => (a n).2) atTop (𝓝 x₀) := (continuous_snd.tendsto _).comp ht
  have hs := screen_limit (y:=y) hx₀.1 ht₂ (hw.mono fun _ h => h.2.1)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r,S] using ((((ht₁.dist (tendsto_const_nhds (x:=w))).const_mul (4:ℝ)).mul_const
      ‖torusFreeGenerator 1 f‖).add
      ((hv.sub (tendsto_const_nhds (x:=g.potentialAt j₀ w z))).norm.mul_const ‖(f:UnitTorusL2)‖)).add
        ((hs.sub (tendsto_const_nhds (x:=S))).norm.mul_const ‖(f:UnitTorusL2)‖)
  have hd (n) (hn : g.Room (a n).1 ∧ Allows β (a n).1 (a n).2) :
      ‖p.graphOp hn.1 (a n).2 z (p.graphVector z k (a n) - f)‖ ≤ r n := by
    rw [map_sub,p.graphVector_eq hn.1 hn.2,p.graph_eval,← p.graph_eval h hx₀ z k,norm_sub_rev]
    exact p.graph_diff h hn.1 z _ _ _
  have hu : Tendsto (fun n => ‖(p.graphVector z k (a n) : UnitTorusL2)-(f:UnitTorusL2)‖)
      atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun n => 2*(t₀/β)*r n) atTop (𝓝 0) by simpa using hr.const_mul (2*(t₀/β)))
    filter_upwards [hw] with n hn
    rw [← Submodule.coe_sub]
    exact (p.graph_invert hn.1 hn.2 z _).trans (mul_le_mul_of_nonneg_left (hd n hn)
      (by have := q.beta; have := Mass.pos y; positivity))
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hu,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  let C := q.setup.potential/g.startTime+t₀⁻¹
  have h₁ := ((hr.add (hu.const_mul C)).const_mul 2).const_mul (4*‖kinetic v‖)
  rw [mul_zero,add_zero,mul_zero,mul_zero] at h₁
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h₁
  filter_upwards [hw] with n hn
  rw [← map_sub]
  apply (p.graph_estimate hn.1 hn.2 z _ v).trans
  rw [Submodule.coe_sub]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (hd n hn) le_rfl) (by norm_num)) (by positivity)


end Shot
end Gauge
end Critical.Shield.Method.Vary

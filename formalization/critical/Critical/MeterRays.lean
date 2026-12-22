import Critical.MeterOsc

/-! Compactness applies on each face separately. A limit radius need
not itself be tested and the mean need not be continuous across an
insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

open Trajectory (LocalRay)

private theorem next_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {a v : E} {V : ℝ} {U : E → Prop} (hu : ∀ᶠ u in 𝓝 a, U u)
    (hV : 0 < V) (h : LocalRay F a v (V/4)) :
    ∀ᶠ u in 𝓝 a, ∀ G : E → ℝ, ∀ D : ℝ, D*‖v‖ ≤ V/4 →
      (∀ {x y : E}, U x → U y → |(F x-F y)-(G x-G y)| ≤ D*dist x y) → LocalRay G u v V := by
  obtain ⟨S,hS,hf⟩ := h (V/2) (by linarith)
  have he : Continuous (fun p : E × ℝ => p.1 + p.2 • v) := by fun_prop
  have hh : ∀ᶠ p : E × ℝ in 𝓝 (a,0), U (p.1 + p.2 • v) := by
    have hc := he.tendsto (a,0)
    simp only [zero_smul,add_zero] at hc
    exact hc.eventually hu
  rw [nhds_prod_eq] at hh
  obtain ⟨S',hs,T,ht,h₁⟩ := Filter.mem_prod_iff.mp hh
  let R := S ∩ S' ∩ {x | U x}
  have hr : R ∈ 𝓝 a := inter_mem (inter_mem hS hs) hu
  filter_upwards [eventually_mem_nhds_iff.mpr hr] with u hu'
  intro G D hd hl r h'
  refine ⟨R,hu',?_⟩
  filter_upwards [hf,mem_nhdsWithin_of_mem_nhds ht,self_mem_nhdsWithin] with b hb hb' hp
  intro z hz
  have hb₀ : 0 < b := hp
  have hg := hl (show U (z+b • v) from h₁ (show (z,b) ∈ S' ×ˢ T from ⟨hz.1.2,hb'⟩)) hz.2
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hb₀,
    mul_left_comm D] at hg
  rw [Real.dist_eq]
  have h₀ := hb z hz.1.1
  rw [Real.dist_eq] at h₀
  have hh₀ := abs_sub_le (G (z+b • v)-G z) (F (z+b • v)-F z) 0
  rw [sub_zero,sub_zero,abs_sub_comm (G (z+b • v)-G z)] at hh₀
  exact hh₀.trans ((add_le_add hg h₀).trans (by linarith only [mul_le_mul_of_nonneg_left hd hb₀.le, mul_pos hV hb₀, mul_lt_mul_of_pos_right h' hb₀]))

private theorem compact_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a v : E} {V β C : ℝ} {U : E → Prop} (L : ℝ) (f : ℝ → E → ℝ)
    (H : ℝ → Prop) (hu : ∀ᶠ u in 𝓝 a, U u) (hV : 0 < V)
    (ha : ∀ x, H x → LocalRay (f x) a v (V/4))
    (hb : ∀ x y, H x → H y → x ≤ 0 → y ≤ 0 → ∀ {w u : E}, U w → U u →
      |(f x w-f x u)-(f y w-f y u)| ≤ osc β x y * C * dist w u) :
    ∀ᶠ u in 𝓝 a, ∀ y ∈ Icc L 0, H y → LocalRay (f y) u v V := by
  let T (K : Set ℝ) := ∀ᶠ u in 𝓝 a, ∀ y ∈ K, H y → LocalRay (f y) u v V
  refine IsCompact.induction_on (p := T) isCompact_Icc ?_ ?_ ?_ ?_
  · exact .of_forall fun _ _ h => h.elim
  · intro a b hab hh
    exact hh.mono fun _ h y hy => h y (hab hy)
  · intro a b ha hb'
    exact (ha.and hb').mono fun _ h y hy =>
      hy.elim (fun h₁ => h.1 y h₁) (fun h₁ => h.2 y h₁)
  intro a _
  have ht : Tendsto (fun p : ℝ × ℝ => osc β p.1 p.2*C*‖v‖) (𝓝 (a,a)) (𝓝 0) := by
    simpa only [zero_mul] using ((osc_tendsto β (a := a)).mul_const C).mul_const ‖v‖
  have he := ht.eventually (gt_mem_nhds (show (0:ℝ) < V/4 by positivity))
  rw [nhds_prod_eq] at he
  obtain ⟨U,hU,T',hH,hh⟩ := Filter.mem_prod_iff.mp he
  let B := U ∩ T' ∩ Icc L 0
  refine ⟨B,inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hU hH)) self_mem_nhdsWithin,?_⟩
  by_cases hm : ∃ x ∈ B, H x
  · obtain ⟨x,hx,p⟩ := hm
    filter_upwards [next_ray hu hV (ha x p)] with u hh'
    intro y hy r
    have hh₀ : osc β x y * C * ‖v‖ < V/4 := @hh (x,y) ⟨hx.1.1,hy.1.2⟩
    exact hh' _ _ hh₀.le (hb x y p r hx.2.2 hy.2.2)
  exact .of_forall fun _ y hy he' => (hm ⟨y,hy,he'⟩).elim

theorem uniform_ray (s : Gauge W φ m B A) {L V : ℝ} {v : Input}
    (hu : ∀ᶠ u in 𝓝 w, s.Room u) (hV : 0 < V) :
    ∀ᶠ u in 𝓝 w, ∀ y ∈ Icc L 0, s.Shot y → LocalRay (s.view y) w v (V/4) →
      LocalRay (s.view y) u v V := by
  let good (j : ℕ) (u : Input) (y : ℝ) :=
    s.Shot y ∧ s.grid.firstFace y = j ∧ LocalRay (s.view y) w v (V/4) → LocalRay (s.view y) u v V
  have hall : ∀ᶠ u in 𝓝 w, ∀ j ∈ Set.Iic s.grid.k, ∀ y ∈ Icc L 0, good j u y := by
    apply (eventually_all_finite (finite_Iic _)).mpr
    intro j hj
    obtain ⟨C,_,hb⟩ := s.view_mixed (show j ≤ s.grid.k from hj)
    let H (x : ℝ) := s.Shot x ∧ s.grid.firstFace x = j ∧ LocalRay (s.view x) w v (V/4)
    refine compact_ray (β := β) (C := C) L s.view H hu hV (fun _ h => h.2.2) ?_
    intro x y h₁ h₂ hx hy u z h' g'
    exact hb h₁.1 h₂.1 hx hy h₁.2.1 h₂.2.1 h' g'
  exact hall.mono fun _ hh y hy p hr => hh _ p.bound y hy ⟨p,rfl,hr⟩

end Gauge
end Critical.Shield.Method.Vary

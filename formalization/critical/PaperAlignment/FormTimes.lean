import PaperAlignment.FormPhysical

/-! Compactness of the physical clock parameters. The ratio ε/r → 0
forces the observation index to go to infinity even in the initial
branch and when the latest mesh interval is shortened. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 3200000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 150000
open Alarm.Mass

theorem steps_of_separated
    (hs : Tendsto (fun n => (v n).p.i.ε/(v n).radius) atTop (𝓝 0)) :
    Tendsto (fun n => (v n).j) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro k
  let c := (1+q.setup.g)^(k+1)
  have he := (hs.pow 2).const_mul c
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with n hn
  by_contra! h
  have ho : (v n).p.Origin W φ (L+1) B := (v n).allowed
  have hg := q.setup.ratio
  have ht := (Direct.few_steps ho h.le).trans (mul_le_mul_of_nonneg_left
    (micro_sq_le ho.start.hl ho.start.hb (v n).p.i) (by positivity))
  have hr : (v n).radius^2 = (v n).time := Real.sq_sqrt ((v n).p.r.pos _).le
  apply not_le_of_gt hn
  rw [div_pow,← mul_div_assoc,hr,one_le_div (show 0 < (v n).time from (v n).p.r.pos _)]
  exact ht

structure StableClock (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B))
    (x M : ℝ) : Prop where
  positive : 0 < M
  phase : Nonempty (Timing v)
  center : Tendsto (fun n => (v n).p.x) atTop (𝓝 x)
  margin_limit : Tendsto (margin v) atTop (𝓝 M)
  relative_time : Tendsto (fun n => Seed.elapsed (v n).p.i (v n).p.τ
    ((v n).p.r.t ((v n).j+1))) atTop (𝓝 (1+x-M))
  branch : (∀ n, (v n).site.microscopic) ∨ (∀ n, ¬ (v n).site.microscopic)

theorem stabilize (hs : Tendsto (fun n => (v n).p.i.ε/(v n).radius) atTop (𝓝 0)) :
    ∃ (ρ : ℕ → ℕ) (x M : ℝ), StrictMono ρ ∧ StableClock (v ∘ ρ) x M := by
  have hj := steps_of_separated hs
  have ho (n) : (v n).p.Origin W φ (L+1) B := (v n).allowed
  have hb (n : ℕ) : margin v n ∈ Set.Icc (β/3) (1+2*β/1000) :=
    (ho n).regular.margin _ (v n).inside
  obtain ⟨γ,hγ,σ,hσ,hγt⟩ := isCompact_Icc.tendsto_subseq (fun n => (v n).phase_mem)
  obtain ⟨M,hM,ξ,hξ,hm⟩ := isCompact_Icc.tendsto_subseq (fun n => hb (σ n))
  have hx (n) : (v n).p.x ∈ Set.Icc _ _ := abs_le.mp (ho n).clock
  obtain ⟨x,_,ψ,hψ,hx₀⟩ := isCompact_Icc.tendsto_subseq (fun n => hx (σ (ξ n)))
  let τ := σ ∘ ξ ∘ ψ
  have hτ : StrictMono τ := hσ.comp (hξ.comp hψ)
  have hγ' : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr
    (add_pos zero_lt_one q.setup.ratio)) hγ.1
  have hp : 0 < M := lt_of_lt_of_le (div_pos q.setup.beta (by norm_num)) hM.1
  have hh : ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ((∀ n, (v (τ (ρ n))).site.microscopic) ∨
      (∀ n, ¬ (v (τ (ρ n))).site.microscopic)) := by
    by_cases h : ∃ᶠ n in atTop, (v (τ n)).site.microscopic
    · obtain ⟨ρ,hr,hu⟩ := extraction_of_frequently_atTop h
      exact ⟨ρ,hr,.inl hu⟩
    obtain ⟨ρ,hr,hu⟩ := extraction_of_frequently_atTop (not_frequently.mp h).frequently
    exact ⟨ρ,hr,.inr hu⟩
  obtain ⟨ρ,hr,hu⟩ := hh
  let w := v ∘ τ ∘ ρ
  have ht : Timing w := ⟨γ,hγ',hγt.comp (hξ.comp (hψ.comp hr)).tendsto_atTop,
    hj.comp (hτ.comp hr).tendsto_atTop⟩
  have he : Tendsto (fun n => (w n).p.x) atTop (𝓝 x) := hx₀.comp hr.tendsto_atTop
  have hf : Tendsto (margin w) atTop (𝓝 M) := hm.comp (hψ.comp hr).tendsto_atTop
  refine ⟨τ ∘ ρ,x,M,hτ.comp hr,hp,⟨ht⟩,he,hf,?_,hu⟩
  refine ((he.const_add 1).sub hf).congr' (.of_forall fun n => ?_)
  change 1 + (w n).p.x - (1 + (w n).p.x - _) = _
  rw [sub_sub_cancel]
  rfl

end Critical.Shield.Method
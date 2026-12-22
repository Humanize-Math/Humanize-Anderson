import Critical.AlarmPulseNorm
import Critical.AlarmRepairLimit

/-! The finite observation family has strongly convergent subsequences
in the real chart, with limiting norm one. The center of a moving
probe need only lie in the two-width observation neighborhood. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 960000

namespace PulseLimit
variable (v : Pulse) (a : ℕ → Window) (y : ℕ → UnitTorus)

theorem compact (h : Tendsto (fun n => (a n).L) atTop atTop)
    (hy : ∀ n, dist (y n) (a n).z ≤ 2*Real.sqrt (a n).t) :
    ∃ (ρ : ℕ → ℕ) (f : EuclideanRealL2), StrictMono ρ ∧ ‖f‖ = 1 ∧
      Tendsto (fun n => (a (ρ n)).view
        (v.fixed (Real.sqrt (a (ρ n)).t) (y (ρ n)))) atTop (𝓝 f) := by
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  let w n := Real.sqrt (a n).t
  have hw (n) : 0 < w n := Real.sqrt_pos.mpr (a n).pos
  have hi : Tendsto w atTop (𝓝[>] 0) := by
    simpa only [Window.L,Function.comp_def,inv_inv] using tendsto_inv_atTop_nhdsGT_zero.comp h
  have hsmall : ∀ᶠ n in atTop, w n*v.δ < 1/2 :=
    ((hi.mono_right nhdsWithin_le_nhds).mul_const v.δ).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨t,ht,ht'⟩ := extraction_of_frequently_atTop hsmall.frequently
  let x n := y n - (a n).z
  let L n := (a n).L
  let hp n : Fact (0 < L n) := ⟨(a n).lpos⟩
  let u n := @rareCenteredUnitRealification (L n) (hp n) (input v (hw n) (x n))
  have hu (n) : ‖u (t n)‖ ≤ ‖u (t 0)‖ := by
    have hh (i) : ‖u (t i)‖^2 = ∫ z, v.p z ^ 2 := by
      unfold u
      rw [rareCenteredUnitRealification_norm_eq _ _ (real v _ _),input,
        LinearIsometryEquiv.norm_map]
      exact v.periodized_norm_sq _ (ht' i)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hh n).trans (hh 0).symm).le
  obtain ⟨ρ,e,hρ,hh⟩ := exists_weak_vector_family_subsequence_real
    (fun _ : Unit => ‖u (t 0)‖) (fun _ => norm_nonneg _) (fun _ n => u (t n)) (fun _ => hu)
  let r := t ∘ ρ
  have hr : StrictMono r := ht.comp hρ
  have he := tendsto_rareCenteredHeat_strong_of_tight_weak (L ∘ r) (fun _ => v.γ)
    (fun n => hp (r n)) (fun _ => v.time) v.time (h.comp hr.tendsto_atTop)
    tendsto_const_nhds (u ∘ r) (e ()) (norm_nonneg _) (fun n => hu (ρ n)) (hh ()).2
    (fun ε hε => ⟨v.δ+2,.of_forall fun n => (@tail v _ (hw (r n)) (x (r n))
      (by rw [dist_zero_right]; simpa only [x,dist_eq_norm] using hy (r n)) (hp (r n))).trans_lt
        (sq_pos_of_pos hε)⟩)
  let f := ‖v.euclidean v.γ‖⁻¹ • rareEuclideanHeat v.time (e ())
  have hv : Tendsto (fun n => (a (r n)).view (v.fixed (w (r n)) (y (r n)))) atTop (𝓝 f) :=
    (he.const_smul ‖v.euclidean v.γ‖⁻¹).congr' (.of_forall fun n =>
      (@fixed v _ (hw (r n)) (y (r n)) (a (r n)).z (hp (r n))).symm)
  refine ⟨r,f,hr,tendsto_nhds_unique hv.norm (Metric.tendsto_nhds.mpr ?_),hv⟩
  intro ε hε
  filter_upwards [(hi.comp hr.tendsto_atTop).eventually (v.fixed_limit hε)] with n hn
  change dist ‖@chart (a (r n)).z (L (r n)) (hp (r n)) (v.fixed (w (r n)) (y (r n)))‖ 1 < ε
  rw [Real.dist_eq,@chart_norm_eq _ _ (hp (r n)) _ (fixed_real v _ _)]
  exact hn _

private theorem fixed_subsequence {I : Type} [Finite I] (j : ℕ → I) :
    ∃ (i : I) (ρ : ℕ → ℕ), StrictMono ρ ∧ ∀ n, j (ρ n) = i := by
  have hh : ∃ i : I, ∃ᶠ n in atTop, j n = i := by
    by_contra! h
    have hv : ∀ᶠ n in atTop, ∀ i, j n ≠ i := eventually_all.mpr
      fun i => not_frequently.mp (h i)
    obtain ⟨n,hn⟩ := hv.exists
    exact hn _ rfl
  obtain ⟨i,hi⟩ := hh
  exact ⟨i,extraction_of_frequently_atTop hi⟩

end PulseLimit

def High.test {w : Window} {H : ℝ} (p : High w H) := w.probes.p p.i p.y

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}

def orbitBank {d : ℕ} (u : Fin d → Pulse) [NeZero d] : Bank where
  m := Pulse.size d
  nonempty := ⟨(Pulse.size_pos d).ne'⟩
  list := Pulse.orbit u

structure Family (m : Method q.setup) where
  d : ℕ
  u : Fin d → Pulse
  pos : NeZero d
  probes : m.probes = @Pulse.probes d u pos ∨ m.probes = (@orbitBank d u pos).tests

theorem Family.identify (k : Family m) :
    ∃ unit : Bool, ∀ (w : ℝ) (i : Fin (m.probes w).m) (y : UnitTorus),
      ∃ j, (m.probes w).p i y = PulseLimit.chosen (Pulse.orbit k.u j) unit w y := by
  rcases k.probes with h|h
  · rw [h]
    exact ⟨false,fun _ i _ => ⟨i,rfl⟩⟩
  · rw [h]
    exact ⟨true,fun _ i _ => ⟨i,rfl⟩⟩

theorem joint_high (hr : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (a : Family m) (p : HighIndex v z) :
    ∃ (ρ : ℕ → ℕ) (f : EuclideanRealL2), StrictMono ρ ∧ ‖f‖ = 1 ∧
      (∀ n, unitTorusL2Conjugation (p (ρ n)).test = (p (ρ n)).test) ∧
      Tendsto (fun n => (windows v z (ρ n)).view (p (ρ n)).test) atTop (𝓝 f) ∧
      Nonempty (Series (v ∘ ρ) (z ∘ ρ)) := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    have hh := Visit.period hl (fun n => (hr n).high)
    simp only [one_div] at hh
    exact hh
  obtain ⟨unit,hu⟩ := a.identify
  choose i hi using fun n => hu (v n).radius (p n).i (p n).y
  have he (n) : (p n).test = PulseLimit.chosen (Pulse.orbit a.u (i n)) unit (v n).radius (p n).y := hi n
  obtain ⟨j,t,ht,ht'⟩ := PulseLimit.fixed_subsequence i
  obtain ⟨s,f,hs,hf,hh⟩ := PulseLimit.compact (Pulse.orbit a.u j)
    (windows v z ∘ t) (fun n => (p (t n)).y) (hp.comp ht.tendsto_atTop)
    (fun n => (p (t n)).near)
  have hc : Tendsto (fun n => (windows v z (t (s n))).view (p (t (s n))).test) atTop (𝓝 f) := by
    simp only [he,ht']
    exact PulseLimit.chosen_limit (Pulse.orbit a.u j) unit (windows v z ∘ t ∘ s)
      (fun n => (p (t (s n))).y) hf hh
  obtain ⟨ρ,hρ,h⟩ := select_series (b := v ∘ t ∘ s) (fun n => hr (t (s n))) (z ∘ t ∘ s)
  refine ⟨t ∘ s ∘ ρ,f,ht.comp (hs.comp hρ),hf,?_,hc.comp hρ.tendsto_atTop,h⟩
  intro n
  rw [he]
  exact PulseLimit.chosen_real _ _ _ _

end Critical.Shield.Alarm


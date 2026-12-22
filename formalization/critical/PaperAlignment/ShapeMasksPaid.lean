import PaperAlignment.ShapeMasksWeak

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryByMasks : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

variable {J : ℝ} {e : EuclideanRealL2}

namespace Series
variable {x : Series v z}

theorem Moved.vary_solution (b : x.Moved d f h)
    (hT : TalentiSharpSobolev4) (hr : ∀ n, (v n).p.Origin W (χ n) L B) (ha : Sparse W v z) (hg : Matrices v)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    Nonempty (Solution h (x.R d f) f hs) := by
  obtain ⟨ρ,hρ,_,_,⟨b⟩⟩ := b
  exact b.vary_solution hT (fun n => hr (ρ n)) (ha.sub hρ) (hg.sub hρ) hs (ht.comp hρ.tendsto_atTop)

theorem MovingHistory.vary_known (b : x.MovingHistory h e J) (hT : TalentiSharpSobolev4)
    (hr : ∀ n, (v n).p.Origin W (χ n) L B) (ha : Sparse W v z) (hg : Matrices v)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop) : x.Known h e J := by
  refine ⟨b.current.vary_solution hT hr ha hg zero_lt_one x.current,?_⟩
  intro hj η hη
  obtain ⟨⟨ρ,hρ,⟨a⟩⟩,h₁⟩ := b.past hj
  have ht : Tendsto (x.mark e) atTop (𝓝 (a.μ * ‖e‖^2)) :=
    a.vary_limit (fun n => hr (ρ n)) (hj.comp hρ.tendsto_atTop) (hp.comp hρ.tendsto_atTop) (hg.sub hρ) e
  have he : a.μ * ‖e‖^2 < J * ‖e‖^2 + η :=
    (mul_le_mul_of_nonneg_right a.upper (sq_nonneg _)).trans_lt (lt_add_of_pos_right _ hη)
  exact (h₁.and_eventually (ht.eventually (gt_mem_nhds he))).mono fun j hh =>
    ⟨hh.1.vary_solution hT hr ha hg (x.positive j) (x.ratio hj j),hh.2⟩

end Series

variable {F : ℕ → EuclideanRealL2} {X : ℕ → Space Ω → ℕ → ℝ}
  {bad : ℕ → ℕ → Set (Space Ω)} {hr : ∀ n, (v n).p.Origin W (χ n) L B}

structure VaryByMasks (hr : ∀ n, (v n).p.Origin W (χ n) L B) (F : ℕ → EuclideanRealL2)
    (X : ℕ → Space Ω → ℕ → ℝ) (bad : ℕ → ℕ → Set (Space Ω)) (J : ℝ) : Prop where
  probes : ∀ ρ ω h, Along F X bad ρ ω h → VaryFocus hr ρ ω →
    ∀ (x : Series (v ∘ ρ) ω) (p : HighIndex (v ∘ ρ) ω) (g : EuclideanRealL2), ‖g‖ = 1 →
    Tendsto (fun n => (windows (v ∘ ρ) ω n).view (p n).test) atTop (𝓝 g) →
    x.Moved 0 g h
  tests : ∀ ρ ω h, Along F X bad ρ ω h → VaryFocus hr ρ ω →
    ∀ (x : Series (v ∘ ρ) ω) (p : LowIndex (v ∘ ρ) ω) (e : EuclideanRealL2),
      Rays p e → x.MovingHistory h e J

theorem VaryByMasks.identified (b : VaryByMasks hr F X bad J) (hT : TalentiSharpSobolev4)
    (hl : Tendsto (length v) atTop atTop) (hg : Matrices v) : VaryIdentified hr F X bad J := by
  constructor
  · intro ρ ω h h₀ hc x p g hu ht
    exact (b.probes ρ ω h h₀ hc x p g hu ht).vary_solution hT (fun n => hr (ρ n))
      (hc.sparse hl h₀.mono) (hg.sub h₀.mono) zero_lt_one x.current
  · intro ρ ω h h₀ hc x p e he
    exact (b.tests ρ ω h h₀ hc x p e he).vary_known hT (fun n => hr (ρ n)) (hc.sparse hl h₀.mono) (hg.sub h₀.mono)
      he.period

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskOperators : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance maskVaryNNLow : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance maskVaryNNHigh : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxRecDepth 3500
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable (x : Series v z)

theorem vary_observed_bound (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) {α : ℝ} (ha : 0 < α) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ‖x.observed ha j n‖ ≤ B := by
  let a := x.testing hp hj 0 ha.le
  let D := 10*q.setup.δ
  let C := (Medium.ceiling α D+1)*(2*(1+α⁻¹)+1)
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have hD := Medium.ceiling_nonneg ha hd
  have hC : 0 ≤ C := by unfold C; positivity
  have hs := x.depth_pos j
  let B := C/(x.depth j/2)
  have hB : 0 ≤ B := div_nonneg hC (half_pos hs).le
  refine ⟨B,hB,?_⟩
  filter_upwards [(x.depth_limit hj j).eventually (lt_mem_nhds (half_lt_self hs)),
    a.vanishing.eventually (gt_mem_nhds zero_lt_one)] with n hn hm
  let w := windows v z n
  let r := (x.track n).medium j
  let S := terminalSmoothing α ((x.track n).level j).s ha.le r.step.pos
  obtain ⟨G,hG,hk,_⟩ := (hr n).reference ((v n).j-j)
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro f
  let u := w.view.adjoint f
  have hh := r.tested_norm hG (hk.trans (matrixKinetic_eq_heat hG)) hd ha
    (((x.track n).prior j).trans hm.le) u
  change ‖w.view (w.t • S (r.effective (S u)))‖ ≤ B*‖f‖
  refine (@chart_le w.z w.L ⟨w.lpos⟩ _).trans ?_
  unfold B
  rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hs),norm_smul,
    Real.norm_of_nonneg w.pos.le,mul_right_comm,mul_comm w.t]
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ w.pos).mp hn.le)
    (norm_nonneg _)).trans (hh.trans (mul_le_mul_of_nonneg_left (w.lift_norm f) hC))

theorem vary_observe (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) {α : ℝ} (ha : 0 < α) :
    ∃ (ρ : ℕ → ℕ) (T : ℕ → RealOp), StrictMono ρ ∧ ∀ j f g,
      Tendsto (fun n => ⟪x.observed ha j (ρ n) f,g⟫_ℝ) atTop (𝓝 ⟪T j f,g⟫_ℝ) := by
  classical
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  choose B hb he using x.vary_observed_bound hr hp hj ha
  let Y (j n : ℕ) := if ‖x.observed ha j n‖ ≤ B j then x.observed ha j n else 0
  have hy (j n) : ‖Y j n‖ ≤ B j := by
    unfold Y
    split
    · assumption
    · rw [norm_zero]
      exact hb j
  obtain ⟨ρ,T,hρ,hh⟩ := exists_weak_operator_family_subsequence_real B hb Y hy
  refine ⟨ρ,T,hρ,fun j f g => ?_⟩
  rw [real_inner_comm g (T j f)]
  refine ((hh j).2 g f).congr' ?_
  filter_upwards [hρ.tendsto_atTop.eventually (he j)] with n hn
  unfold Y
  rw [if_pos hn,real_inner_comm]

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskEnvelope : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3500
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable {x : Series v z} {α : ℝ} {ha : 0 < α}

private theorem comparison {A N t : ℝ} (p d j : ℕ) (ha : 0 ≤ A) (hn : 0 ≤ N)
    (ht : 0 < t) :
    A*((↑(d+j:ℕ):ℝ)+1)^p*t*N ≤ A*((d:ℝ)+1)^p*((j:ℝ)+1)^p*t*N := by
  push_cast
  rw [mul_assoc A (((d:ℝ)+1)^p),← mul_pow]
  gcongr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) j)]

private theorem envelope_le {F : ℕ → ℝ} {a b : ℝ}
    (ht : Tendsto F atTop (𝓝 a)) (hb : ∀ ε > 0, ∀ᶠ n in atTop, F n ≤ b+ε) : a ≤ b := by
  by_contra! h
  have hh := le_of_tendsto ht (hb _ (half_pos (sub_pos.mpr h)))
  linarith

theorem Envelope.vary_identify (hf : x.Envelope ha h)
    (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) :
    ∃ (ρ : ℕ → ℕ) (hρ : StrictMono ρ), ∀ d,
      (x.sub hρ).Fields d ((x.sub hρ).testing (hp.comp hρ.tendsto_atTop)
        (hj.comp hρ.tendsto_atTop) d ha.le) h := by
  obtain ⟨ρ,T,hρ,hT⟩ := x.vary_observe hr hp hj ha
  refine ⟨ρ,hρ,fun d k => ⟨fun j => T (d+j) k.asLp,?_,?_⟩⟩
  · intro j g
    exact hT (d+j) k.asLp g
  obtain ⟨A,p,hA,hk⟩ := hf k
  refine ⟨A*((d:ℝ)+1)^p,p,by positivity,?_⟩
  intro j g hg hc N hN hgate
  rw [radii_square,depth_sub]
  refine le_trans ?_ (comparison p d j hA hN (x.depth_pos _))
  apply envelope_le ((hT (d+j) k.asLp (rareContinuousCompactLp g hg hc)).sub_const _).norm
  exact fun ε hε => hρ.tendsto_atTop.eventually (hk (d+j) g hg hc N hN hgate ε hε)

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskEvidence : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3500
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

variable {J : ℝ} {F : ℕ → EuclideanRealL2} {X : ℕ → Space Ω → ℕ → ℝ}
    {bad : ℕ → ℕ → Set (Space Ω)} {hr : ∀ n, (v n).p.Origin W (χ n) L B}

theorem Series.Envelope.vary_moved {x : Series v z} {α : ℝ} {ha : 0 < α}
    (hf : x.Envelope ha h) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hg : Matrices v) (sp : Sparse W v z) (hα : α ≤ 1/4) (d : ℕ) (f : EuclideanRealL2) :
    x.Moved d f h := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period sp.large (fun n => (hr n).high)
  obtain ⟨ρ,hρ,hh⟩ := hf.vary_identify hr hp hj
  let a := (x.sub hρ).testing (hp.comp hρ.tendsto_atTop)
    (hj.comp hρ.tendsto_atTop) d ha.le
  have b : (x.sub hρ).Aligned d a := ⟨ha,fun _ => rfl⟩
  exact ⟨ρ,hρ,a,false,⟨b.vary_moving (fun n => hr (ρ n)) (hj.comp hρ.tendsto_atTop)
    (hg.sub hρ) (sp.sub hρ) hα (hh d) f⟩⟩

theorem vary_steps_of_later (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hl : Tendsto (length v) atTop atTop) (hm : ∀ n, ¬ (v n).site.microscopic) :
    Tendsto (fun n => (v n).j) atTop atTop := by
  refine tendsto_atTop.mpr fun K => ?_
  let G := (1+q.setup.g)^(K+1)
  have he := (tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp hl
  have hz := he.mul_const (Real.sqrt G)
  rw [zero_mul] at hz
  filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one)] with n hn
  by_contra! h
  apply hm n
  have hs := Direct.few_steps (hr n) (le_of_lt h)
  rw [← (hr n).at_start,(v n).p.r.start] at hs
  have hL : 0 ≤ (v n).p.i.length^(-20:ℝ) :=
    Real.rpow_nonneg (v n).p.i.length_pos.le _
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hL).trans ?_
  rw [Real.sqrt_mul (by exact pow_nonneg (add_pos zero_lt_one q.setup.ratio).le _),← mul_assoc]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hn.le

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryTestingSeries : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3500
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable {x : Series v z} {α : ℝ} {a : RareWeightedProbeFamily}

theorem vary_weighted_moved (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hg : Matrices v) (sp : Sparse W v z) (ha : 0 < α) (hα : α ≤ 1/4)
    {G : RareWeightedTestIndex → ℕ → ℝ}
    (hw : Weighted a (x.observed ha) G (fun j n => (v n).relative j))
    (hm : Matches a G (fun j => mul_pos ha (x.depth_pos j)) h) :
    ∀ d f, x.Moved d f h := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period sp.large (fun n => (hr n).high)
  obtain ⟨ρ,hρ,ht⟩ : ∃ ρ : ℕ → ℕ, ∃ hρ : StrictMono ρ, (x.sub hρ).Envelope ha h := by
    obtain ⟨ρ,T,hρ,hT⟩ := x.vary_observe hr hp hj ha
    have hh := weighted_weak_error ((hw.sub hρ).weak hT)
      (fun j => mul_pos ha (x.depth_pos j))
      (fun j R Q i k => (hm j R Q i k).comp hρ.tendsto_atTop)
      (fun j => Real.sqrt_pos.mpr (x.depth_pos j)) (x.depth_upper hj)
      zero_lt_one (shrink_pos q) x.depth_lower (fun j =>
        (x.relative_limit hj j).comp hρ.tendsto_atTop)
    refine ⟨ρ,hρ,fun k => ?_⟩
    obtain ⟨D,p,hD,hk⟩ := hh k
    refine ⟨D,p,hD,fun j g hm hc N hN hgate ε hε => ?_⟩
    have hb := hk j g hm hc N hN hgate
    dsimp only at hb
    rw [Real.sq_sqrt (x.depth_pos j).le] at hb
    simp_rw [depth_sub,observed_sub]
    exact (((hT j k.asLp (rareContinuousCompactLp g hm hc)).sub_const _).norm.eventually
      (gt_mem_nhds (hb.trans_lt (lt_add_of_pos_right _ hε)))).mono fun _ he => he.le
  intro d f
  obtain ⟨σ,hσ,r,b,hh⟩ := ht.vary_moved (fun n => hr (ρ n)) (hj.comp hρ.tendsto_atTop)
    (hg.sub hρ) (sp.sub hρ) hα d f
  exact ⟨ρ ∘ σ,hρ.comp hσ,r,b,hh⟩

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryTestingMarked : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable {x : Series v z} {α J : ℝ} {a : TestingScale (windows v z)}

private theorem vary_marked_extension (b : x.Aligned 1 a)
    (hr : ∀ n, (v n).p.Origin W (χ n) L B) {c : ℝ} (hc : 0 ≤ c)
    (l : Direct.List) (ht : ∀ i, Tendsto (fun p =>
      ‖x.perturbed b.pos.le (l.probe i).asLp p‖^2) rareIteratedLimit (𝓝 (c*‖(l.probe i).asLp‖^2)))
    (f : EuclideanRealL2) :
    Tendsto (fun p => ‖x.perturbed b.pos.le f p‖^2) rareIteratedLimit (𝓝 (c*‖f‖^2)) := by
  let C := Medium.ceiling a.α (10*q.setup.δ)
  have hC : 0 ≤ C := Medium.ceiling_nonneg b.pos (mul_pos (by norm_num) q.setup.pos)
  suffices hh : Tendsto (fun p => ‖x.distorted 1 a false p f‖) rareIteratedLimit
      (𝓝 (Real.sqrt c*‖f‖)) by
    simpa only [perturbed_eq b,mul_pow,Real.sq_sqrt hc] using hh.pow 2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < C+Real.sqrt c+1 := by positivity
  obtain ⟨i,hi⟩ := l.dense.exists_dist_lt f (div_pos (half_pos hε) hd)
  let g := (l.probe i).asLp
  change dist f g < _ at hi
  rw [dist_eq_norm,lt_div_iff₀ hd,mul_comm,add_mul,add_mul,one_mul] at hi
  have hh : Tendsto (fun p => ‖x.distorted 1 a false p g‖) rareIteratedLimit
      (𝓝 (Real.sqrt c*‖g‖)) := by
    simpa only [perturbed_eq b,Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hc] using (ht i).sqrt
  filter_upwards [b.vary_size hr,Metric.tendsto_nhds.mp hh _ (half_pos hε)] with p hp ht'
  let A := x.distorted 1 a false p
  have hu : dist ‖A f‖ ‖A g‖ ≤ C*‖f-g‖ := by
    rw [Real.dist_eq]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact A.le_of_opNorm_le hp _
  have hv : dist (Real.sqrt c*‖g‖) (Real.sqrt c*‖f‖) ≤ Real.sqrt c*‖f-g‖ := by
    rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)
  exact (dist_triangle ‖A f‖ ‖A g‖ _).trans_lt ((add_le_add hu
    ((dist_triangle _ (Real.sqrt c*‖g‖) _).trans (add_le_add ht'.le hv))).trans_lt
    (by linarith only [hi,norm_nonneg (f-g)]))

theorem vary_mark_countable (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop) (ha : 0 < α)
    {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ J) (l : Direct.List)
    (ht : ∀ i, Tendsto (fun p => ‖x.perturbed ha.le (l.probe i).asLp p‖^2)
      rareIteratedLimit (𝓝 (c*‖(l.probe i).asLp‖^2))) : Nonempty (x.Marked J) := by
  have b : x.Aligned 1 (x.testing hp hj 1 ha.le) := ⟨ha,fun _ => rfl⟩
  exact ⟨⟨α,ha.le,c,hc,hu,fun k => vary_marked_extension b hr hc l ht k.asLp⟩⟩

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryTestingJoint : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3500
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

variable {M J : ℝ} {X : ℕ → Space Ω → ℕ → ℝ}

namespace Schedule
variable (b : Schedule v)

theorem vary_purchased (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hl : Tendsto (length v) atTop atTop) (hg : Matrices v)
    (hc : Changes v M b.a b.pos X) (hm : Marks v M J) :
    ∃ d : Faults v M, VaryByMasks hr b.target X d.bad J := by
  obtain ⟨cf,hcf⟩ := hc.faults
  obtain ⟨mf,hmf⟩ := hm.faults
  obtain ⟨d,hd⟩ := cf.two mf
  have he (ρ ω h) (h₀ : Along b.target X d.bad ρ ω h) (hf : VaryFocus hr ρ ω)
      (x : Series (v ∘ ρ) ω) :
      (∀ j f, x.Moved j f h) ∧ Nonempty (x.Marked J) := by
    obtain ⟨hs,ht⟩ := hd ρ ω h₀.avoid
    have hu := b.timing.steps.comp h₀.mono.tendsto_atTop
    have hp : Tendsto (fun n => (windows (v ∘ ρ) ω n).L) atTop atTop := by
      simpa only [one_div] using Visit.period (b := v ∘ ρ)
        (hl.comp h₀.mono.tendsto_atTop) (fun n => (hr (ρ n)).high)
    exact ⟨Series.vary_weighted_moved (fun n => hr (ρ n)) hu (hg.sub h₀.mono)
      (hf.sparse hl h₀.mono) b.pos b.small (hcf ρ ω h₀.mono hs x) (b.matching h₀ x),
      Series.vary_mark_countable (fun n => hr (ρ n)) hu hp hm.pos hm.nonnegative hm.upper
        hm.probes (hmf ρ ω h₀.mono ht x)⟩
  refine ⟨d,⟨?_,?_⟩⟩
  · intro ρ ω h h₀ hf x _ g _ _
    exact (he ρ ω h h₀ hf x).1 0 g
  · intro ρ ω h h₀ hf x _ e _
    obtain ⟨h₁,h₂⟩ := he ρ ω h h₀ hf x
    exact ⟨h₁ 0 _,fun _ => ⟨⟨id,strictMono_id,h₂⟩,
      (Eventually.of_forall fun j => h₁ (j+1) _).frequently⟩⟩

theorem vary_signs_paid (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hl : Tendsto (length v) atTop atTop) (hg : Matrices v)
    (step : ∀ n, (v n).Retained)
    (hc : Changes v M b.a b.pos (b.cutReading step)) (hm : Marks v M J) :
    ∃ e : Signs v M step, VaryByMasks hr e.f₀ e.siteX e.bad J := by
  obtain ⟨d,hd⟩ := b.vary_purchased hr hl hg hc hm
  exact ⟨b.signs step d,hd⟩

end Schedule
end Critical.Shield.Alarm
end

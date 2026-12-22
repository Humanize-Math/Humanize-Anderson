import Critical.AlarmPDEData
import Mathlib.Probability.IdentDistrib

/-! Move the whole countable family of probes by the same shift.
Equality of the joint laws preserves all rational linear MGFs,
including integrability at arbitrary slopes. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

section Joint
variable {Z : Type} [MeasurableSpace Z] {μ : ℕ → Measure Z} {L m : ℕ → ℝ} {M : ℝ}

private theorem joint_exp {ν : Measure Z} {X Y : Z → ℕ → ℝ} (h : IdentDistrib X Y ν ν)
    (s : Finset ℕ) (q : s → ℚ) (t : ℝ) :
    IdentDistrib (fun ω => Real.exp (t * ∑ i : s, (q i : ℝ)*X ω i))
      (fun ω => Real.exp (t * ∑ i : s, (q i : ℝ)*Y ω i)) ν ν := by
  let F (x : ℕ → ℝ) := Real.exp (t * ∑ i : s, (q i : ℝ)*x i)
  have hm : Measurable F := by
    unfold F
    apply Measurable.exp
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    exact measurable_const.mul (measurable_pi_apply i.val)
  change IdentDistrib (F ∘ X) (F ∘ Y) ν ν
  exact h.comp hm

def Projections.translate (a : Projections μ L m M) (Y : ℕ → Z → ℕ → ℝ)
    (h : ∀ n, IdentDistrib (a.X n) (Y n) (μ n) (μ n))
    (bad : ℕ → ℕ → Set Z)
    (hb : ∀ k, ∃ b > rate M, ∀ᶠ n in atTop,
      μ n (bad k n) ≤ ENNReal.ofReal (Real.exp (-b*L n))) :
    Projections μ L m M where
  length := a.length
  limit := a.limit
  pos := a.pos
  X := Y
  f := a.f
  integrable s q n θ :=
    (joint_exp (h n) s q (θ*L n)).integrable_snd (a.integrable s q n θ)
  quadratic s q θ η hη :=
    (a.quadratic s q θ η hη).mono fun n hn =>
      (joint_exp (h n) s q (θ*L n)).integral_eq.symm.trans_le hn
  bad := bad
  negligible := hb

theorem joint_center {ν : Measure Z} {X Y : Z → ℕ → ℝ} (h : IdentDistrib X Y ν ν) :
    IdentDistrib (fun ω j => X ω j - ∫ w, X w j ∂ν)
      (fun ω j => Y ω j - ∫ w, Y w j ∂ν) ν ν := by
  let c j := ∫ w, X w j ∂ν
  have he (j) : (∫ w, Y w j ∂ν) = c j := (h.comp (measurable_pi_apply j)).integral_eq.symm
  simp only [he]
  exact h.comp (u := fun x j => x j-c j)
    (measurable_pi_lambda _ fun j => (measurable_pi_apply j).sub measurable_const)

end Joint

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  (v : ℕ → Visit (law P : Measure (Space Ω)) scope)
  {step : ∀ n, (v n).Retained} {M : ℝ}

theorem raw_shifted (f g : ℕ → Endpoint) (n : ℕ) :
    IdentDistrib (fun z j => raw φ (Seed.copy W 0) (v n).p.i
      (Endpoint.diagonal f g (fun i => (v i).radius_pos) n j) z)
      (siteRaw W φ v f g n) (law P : Measure (Space Ω)) (law P : Measure (Space Ω)) := by
  let i := (v n).p.i
  let z := -(v n).site.z
  let Φ := Resampling.field φ (Seed.copy W 0) i
  let μ := (law P : Measure (Space Ω))
  have hm : Measurable Φ := Resampling.field_measurable _ _ _
  have hp : MeasurePreserving (Record.Point.translateField z) (μ.map Φ) (μ.map Φ) := by
    have hl : μ.map Φ = (Seed.product P : Measure (ℕ → Ω)).map
        (φ.sample (Seed.copy W 0) i.ε) := Resampling.field_law _ _ _
    rw [hl]
    exact φ.measurePreserving_sample_translate (Seed.copy W 0) i.positive z
  have hh : IdentDistrib Φ (Record.Point.translateField z ∘ Φ) μ μ :=
    ⟨hm.aemeasurable,(hp.measurable.comp hm).aemeasurable,
      (MeasurePreserving.comp hp (show MeasurePreserving Φ μ (μ.map Φ) from ⟨hm,rfl⟩)).map_eq.symm⟩
  let T (u : FieldSample) (j : ℕ) := rawTest (coupling i.strength i.ε)
    (Endpoint.diagonal f g (fun a => (v a).radius_pos) n j) u
  exact hh.comp (u := T) (measurable_pi_lambda _ fun j => rawTest_measurable _ _)

end Critical.Shield.Alarm


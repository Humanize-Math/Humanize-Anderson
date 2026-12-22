import Critical.ScoreLimit

/-! Compactness contradiction for failed detections along a diagonal
of physical records, possibly using a different method in each row. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {α : ℝ}

namespace Spot
variable {a : ℕ → Spot W φ q L B} {J H D : ℝ} {hb : 0 ≤ D} {d : Direct.List}

def EarlierTests (a : ℕ → Spot W φ q L B) (J : ℝ) : Prop :=
  ∀ r : ℕ → ℕ, StrictMono r → Tendsto (fun n => (a (r n)).v.j) atTop atTop →
    ∃ t : ℕ → ℕ, StrictMono t ∧ Nonempty (Readings (a ∘ r ∘ t) J)

def CloseMatrix (z : Spot W φ q L B) :=
  ∃ (G : KineticMatrix) (hg : matrixCube G (1/8)),
    matrixCube G (1/Real.sqrt z.v.p.i.length) ∧ z.w.a = matrixHeat G hg

theorem escape (hJ : 1 ≤ J) (hH : 0 ≤ H) (hδ : J*(8*(10*q.setup.δ)*(2*H+1)) < 1)
    (hl : Tendsto (fun n => (a n).v.p.i.length) atTop atTop)
    (hg : ∀ n, (a n).CloseMatrix)
    (hw : ∀ n, (a n).m.width.B ≤ D ∧ (a n).w.width ≤ (a n).w.radius)
    (he : expanding hb d (fun n => (a n).w))
    (hr : EarlierTests a J) (hf : ∀ n, (a n).silent H) : False := by
  choose p hp hu using fun n => (a n).get_ray (hf n)
  have ht (n : ℕ) : (a n).w.width ≤ D * Real.sqrt (a n).w.t :=
    mul_le_mul_of_nonneg_right (hw n).1 (Real.sqrt_nonneg _)
  have hx : Defeat (b := fun n => (a n).w) hb d p H :=
    ⟨mul_pos (by norm_num) q.setup.pos,ht,fun n => (hw n).2,fun _ => rfl,
      fun n => (a n).gap,hu,he⟩
  choose G hG h using hg
  have hc : Tendsto G atTop (𝓝 1) := by
    have hh : Tendsto (fun n => 1/Real.sqrt (a n).v.p.i.length) atTop (𝓝 0) := by
      simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div] using hl.inv_tendsto_atTop.sqrt
    change Tendsto (fun n i j => G n i j) atTop (𝓝 fun i j => (1:KineticMatrix) i j)
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]
      exact (h n).1 i j) hh
  obtain ⟨ρ,e,hρ,hp'⟩ := extract_rays (p := p) (period hl) ht hG hc (fun n => (h n).2) hp
  refine (hx.sub hρ).exclude hp' ?_ (zero_le_one.trans hJ) hH hδ
  by_cases hj : Tendsto (fun n => (a (ρ n)).v.j) atTop atTop
  · obtain ⟨t,ht,⟨b⟩⟩ := hr ρ hρ hj
    exact b.norm (hp'.sub ht) (hj.comp ht.tendsto_atTop)
  exact both (a := a ∘ ρ) (p := fun n => p (ρ n)) hp' hJ (fun h => (hj h).elim)

end Spot
end Critical.Shield.Alarm.Selection


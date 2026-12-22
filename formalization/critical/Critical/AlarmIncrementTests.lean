import Critical.AlarmIncrementPaid
import Critical.AlarmTestingPaths

/-! The tested exclusions and the iterated marked limit are both
consequences of estimates on localized cells. The observation
thresholds involve only earlier insertions. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

variable {M J : ℝ} {a : RareWeightedProbeFamily} {α : ℝ} {ha : 0 < α}
  {X : ℕ → Space Ω → ℕ → ℝ}

theorem Paid.limit {Y : ℕ → Space Ω → ℝ} {c : ℝ} {b : ℕ → ℝ}
    (hc : Paid v M Y b) (hb : Tendsto b atTop (𝓝 c)) : Paid v M Y (fun _ => c) := by
  obtain ⟨e,he,J,hJ,hh⟩ := hc
  have ht := (hb.sub_const c).add he
  rw [sub_self,add_zero] at ht
  refine ⟨_,ht,J,hJ,?_⟩
  filter_upwards [hh] with n hn
  rw [show c + (b n - c + e n) = b n + e n by ring]
  exact hn

namespace Increment
def OrdinaryTests (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (d : RareWeightedProbeFamily)
    {α : ℝ} (ha : 0 < α) (X : ℕ → Space Ω → ℕ → ℝ) : Prop :=
  ∃ (K : ℝ) (p : ℕ), 0 < K ∧ ∀ᶠ j in atTop, ∀ R Q i k,
    let u : RareWeightedTestIndex := (j,R,Q,i,k)
    Applied v (difference v d ha X u) (fun n => (v n).relative j) K (units d R Q i k) 0 p

theorem OrdinaryTests.changes (b : OrdinaryTests v a ha X)
    (hl : Tendsto (length v) atTop atTop) (hr : rate M < 3) :
    Changes v M a ha X := by
  obtain ⟨K,p,hK,hh⟩ := b
  refine ⟨cost K,4,cost_nn hK,hh.mono fun j hj R Q i k => ?_⟩
  have hu : 0 ≤ units a R Q i k :=
    mul_nonneg (rareWeightedProbeNorm_nonneg _ (a.compact R i))
      (rareWeightedProbeNorm_nonneg _ (a.compact Q k))
  have he := (hj R Q i k).paid hK hu hl hr
  simpa only [add_zero,mul_comm (units a R Q i k),bill,count] using he

structure MarkTests (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (J : ℝ) where
  probes : Direct.List
  α : ℝ
  pos : 0 < α
  c : ℝ
  nonnegative : 0 ≤ c
  upper : c ≤ J
  tests : ∀ i, ∃ (K H : ℝ) (p : ℕ) (E : ℕ → ℝ),
    0 < K ∧ 0 ≤ H ∧ Tendsto E atTop (𝓝 0) ∧ ∀ᶠ j in atTop,
    Applied v (fun n ω => (v n).markedAt (j+1) pos (probes.probe i).asLp ω -
      c*‖(probes.probe i).asLp‖^2) (fun n => (v n).relative (j+1)) K H (E j) p

theorem endpoint_small (t : Timing v) :
    Tendsto (fun j => (Real.sqrt (t.τ (j+1)))^2 * count (Real.sqrt (t.τ (j+1))))
      atTop (𝓝 0) := by
  have hτ : Tendsto (fun j => t.τ (j+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (show 1 < 1+q.setup.g by linarith only [q.setup.ratio]))
  have ht := hτ.sqrt
  rw [Real.sqrt_zero] at ht
  have hi : Tendsto (fun j => Real.sqrt (t.τ (j+1))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun j => Real.sqrt_pos.mpr (t.τ_pos (j+1))⟩
  have hh := ht.mul ((tendsto_mul_nonlinear_small_log_power 4).comp hi)
  simpa only [count,sq,Function.comp_def,mul_assoc,zero_mul] using hh

def MarkTests.marks (b : MarkTests v J) (t : Timing v)
    (hl : Tendsto (length v) atTop atTop) (hr : rate M < 3) : Marks v M J where
  probes := b.probes
  α := b.α
  pos := b.pos
  c := b.c
  nonnegative := b.nonnegative
  upper := b.upper
  tests i := by
    obtain ⟨K,H,p,E,hK,hH,he,ht⟩ := b.tests i
    have hu := (((endpoint_small t).const_mul (cost K)).const_mul H).add he
    rw [mul_zero,mul_zero,add_zero] at hu
    refine ⟨_,hu,ht.mono fun j hj => ?_⟩
    refine ((hj.paid hK hH hl hr).limit ?_)
    have hx : Tendsto (fun n => (v n).relative (j+1)) atTop
        (𝓝 (Real.sqrt (t.τ (j+1)))) := (t.converge (j+1)).sqrt
    have hc := (((hx.log (Real.sqrt_pos.mpr (t.τ_pos (j+1))).ne').abs.const_add 1).pow 4)
    simpa only [mul_assoc,count] using ((((hx.pow 2).mul hc).const_mul (cost K)).const_mul H).add_const (E j)

end Increment
end Critical.Shield.Alarm


import PaperAlignment.OrbitDomain
import Critical.MaskMethod

noncomputable section
namespace Critical.Amplitude
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open Shield Shield.Pulse
open scoped FixedMass InnerProductSpace Topology ContinuousMap
local instance orbitFormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000


theorem act_distance (r : Axes) (x y : UnitTorus) : dist (r.act x) (r.act y) = dist x y := by
  have hn (r : Axes) (u : UnitTorus) : ‖r.act u‖ ≤ ‖u‖ := by
    rw [pi_norm_le_iff_of_nonempty]
    intro i
    simp only [Axes.act]
    cases r.2 i <;> simpa using (norm_le_pi_norm u (r.1 i))
  rw [dist_eq_norm,dist_eq_norm,← r.act_sub]
  exact le_antisymm (hn r _) (by simpa only [r.back_act] using hn r.back (r.act (x-y)))

theorem pullDomain_supported (r : Axes) (y : UnitTorus) (R : ℝ) (u : UnitTorusDomain) :
    Screen.Supported (pullDomain r u) (testing R (r.back.act y)) ↔
      Screen.Supported u (testing R y) := by
  have move (s : Axes) {x : UnitTorus} {v : UnitTorusDomain}
      (hv : Screen.Supported v (testing R x)) :
      Screen.Supported (pullDomain s v) (testing R (s.back.act x)) := by
    unfold Screen.Supported
    rw [pullDomain_coe]
    filter_upwards [s.pull_coe (v:UnitTorusL2),s.act_preserving.quasiMeasurePreserving.ae hv]
      with z hz ht
    intro he
    rw [hz]
    apply ht
    have hd := act_distance s z (s.back.act x)
    rw [s.act_back] at hd
    simpa only [testing,Metric.mem_closedBall,hd] using he
  refine ⟨?_,move r⟩
  intro hv
  have he : pullDomain r.back (pullDomain r u) = u := by
    apply Subtype.ext
    rw [pullDomain_coe,pullDomain_coe]
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [repr_pull,repr_pull,r.act_back]
  have hx : r.back.back.act (r.back.act y) = y := r.back.back_act y
  simpa only [he,hx] using move r.back hv

def AxisHeat (r : Axes) (a : RealAxis.HeatSymbol) := ∀ k, a.ω (r.act k) = a.ω k

theorem principal_axisHeat (r : Axes) {d : ℝ} (hd : matrixCube (principal d) (1/8)) :
    AxisHeat r (matrixHeat (principal d) hd) := principal_invariant r d

theorem frequency_invariant (r : Axes) (k : Grid 4) : frequency (r.act k) = frequency k := by
  change squareSum (periodicFrequency 1 (r.act k)) = _
  rw [frequency_action,r.act_sq]
  rfl

namespace AxisHeat
variable {r : Axes} {a : RealAxis.HeatSymbol} (ha : AxisHeat r a)

include ha

theorem pick {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/8) : AxisHeat r (Frozen.pick hd hu a) := by
  intro k
  unfold Frozen.pick Frozen.Blend.choose
  split
  · simp only [Frozen.Blend.value,Frozen.Blend.target,ha k,frequency_invariant]
  exact ha k

theorem sensorRef {β : ℝ} (s : Setup β) : AxisHeat r (Method.sensorRef s a) :=
  ha.pick _ _

theorem corr {t : ℝ} (ht : 0 < t) (u : UnitTorusL2) :
    Screen.corr a t (r.pull u) = r.pull (Screen.corr a t u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [Screen.corr_repr a ht,repr_pull,repr_pull,Screen.corr_repr a ht,ha k]

end AxisHeat

namespace Intertwines
variable {r : Axes} {A B : Hamiltonian} (h : Intertwines r A B)
  {a : RealAxis.HeatSymbol} (ha : AxisHeat r a) {t : ℝ} (ht : 0 < t)

include h ha ht

theorem level (u : UnitTorusDomain) :
    Screen.level a (Screen.form B) t (pullDomain r u) =
      Screen.level a (Screen.form A) t u := by
  rw [Screen.level,Screen.level,Screen.form,Screen.form,h u,pullDomain_coe,ha.corr ht,
    LinearIsometry.inner_map_map,LinearIsometry.inner_map_map]

theorem reading (R : ℝ) (y : UnitTorus) (f : UnitTorusL2) :
    Local.reading a B t (testing R (r.back.act y)) (r.pull f) =
      Local.reading a A t (testing R y) f := by
  have he : Local.values a B t (testing R (r.back.act y)) (r.pull f) =
      Local.values a A t (testing R y) f := by
    ext x
    simp only [Local.values,Set.mem_setOf_eq]
    rw [(pullDomain_surjective r).exists]
    simp only [Local.trial,pullDomain_supported,h.level ha ht,pullDomain_coe,
      LinearIsometry.inner_map_map]
  rw [Local.reading,Local.reading,Local.value,Local.value,he]

theorem rayleigh (R : ℝ) (y : UnitTorus) :
    Screen.rayleigh a (Screen.form B) t (testing R (r.back.act y)) =
      Screen.rayleigh a (Screen.form A) t (testing R y) := by
  unfold Screen.rayleigh
  apply congrArg sInf
  ext x
  simp only [Set.mem_setOf_eq]
  rw [(pullDomain_surjective r).exists]
  simp only [pullDomain_supported,h.level ha ht,Screen.mass,pullDomain_coe,
    LinearIsometry.norm_map]

end Intertwines
end Critical.Amplitude

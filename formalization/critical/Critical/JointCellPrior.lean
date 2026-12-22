import Critical.JointCellPath
import Critical.JointCellWindow
import Critical.PairPrefixTapes
import Critical.JointPeelRange

/-! The earlier arcs of a physical scan give Gaussian-size entry
moments. For very high orders the deterministic bound suffices. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


open Scan Force
variable {i : ℕ} {l D A K : ℝ}

def Entry (μ : Measure (Space Ω)) (V : Space Ω → UnitTorusOperator) (l N A : ℝ) :=
  ∀ p : ℕ, 0 < p → Arc.Entries μ p (peeling l) (Real.exp l) V (A*Arc.Scale.price N p)

theorem prior_entries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (e : TailRange) (he : e.z ≤ 1) :
    ∃ K₀ A : ℝ, 0 < K₀ ∧ 0 < A ∧ ∀ᶠ n in atTop,
      ∀ {a : Course (Space Ω) m}, a.i.length = n → AdmissibleRecord W φ q m L B J a →
      roughThreshold e.f n 4 ≤ e.z → ∀ {i}, i < a.r.k → priorSafe a P i →
      ∀ {l}, l ∈ a.r.arc i → ∀ {K}, K₀ ≤ K → PeelPoints a P i l e.f e.z K e.c →
      Entry (supply P) (courseField a i l) l n A := by
  obtain ⟨K₀,N,hK₀,hp⟩ := Scan.peel_window (L := L+1) (B := B) W φ m e.strength e.rate
  obtain ⟨C,γ,hc,hγ,hh⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  obtain ⟨D,hD,hd⟩ := Arc.from_window (μ := supply P)
    e.strength e.top (half_pos e.rate) hc hγ
  refine ⟨K₀,D,hK₀,hD,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ),eventually_ge_atTop N] with n hh' hn hN
  intro a ha ho hz i hi hs l hl K hk hp'
  subst n
  obtain ⟨_,hm,h₁⟩ := hh' rfl ho hi.le hl
  have he' := on_field ho.origin hi hs hl
  have hr := shrink hp' hk
  unfold PeelPoints at hr
  rw [he'] at hr
  have hw := hp ho.origin hN (full (visit hi hs)) i le_rfl l (on_track hi hs hl) he hr
  rw [← he'] at hw
  exact hd (peeling l) hn (Real.exp_pos _) hz hm
    (h₁ (peeling l) (by unfold radiusTime; ring)) hw

theorem uniform_entries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = n →
      AdmissibleRecord W φ q m L B J a → ∀ {i}, i ≤ a.r.k → ∀ {l}, l ∈ a.r.arc i →
      ∀ p : ℕ, Arc.Entries (supply P) p (peeling l) (Real.exp l) (courseField a i l) D := by
  obtain ⟨C,γ,hc,hγ,hh⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have := Source.loss_nonneg γ
  refine ⟨1+2^16*(C*Source.loss γ),by positivity,?_⟩
  filter_upwards [hh] with n hh'
  intro a ha ho i hi l hl p
  obtain ⟨_,hm,h₁⟩ := hh' ha ho hi hl
  exact Arc.uniform_range (Real.exp_pos _) hγ hc le_rfl (by linarith only [Real.exp_pos l])
    hm (h₁ (peeling l) (by unfold radiusTime; ring))

theorem Entry.mono {N : ℝ} (hn : 1 ≤ N) {V : Space Ω → UnitTorusOperator}
    (h : Entry (supply P) V l N A) (ha : 0 ≤ A) (he : A ≤ D) :
    Entry (supply P) V l N D := by
  intro p hp
  have := Arc.Scale.pos hn p
  exact (h p hp).mono (Real.exp_pos _) (by positivity) (mul_le_mul_of_nonneg_right he this.le)

theorem Entry.combine {V U T : Space Ω → UnitTorusOperator} {N : ℝ} (hn : 1 ≤ N)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hm : ∀ f, Measurable fun z => U z f) (ht : ∀ f, Measurable fun z => T z f)
    (hr : ∀ z f, unitTorusL2Conjugation (U z f) = U z (unitTorusL2Conjugation f))
    (he : ∀ z, T z = V z + U z)
    (hV : Entry (supply P) V l N A)
    (hU : PointPrice (supply P) U (Real.exp l) N D 8)
    (hT : ∀ p, Arc.Entries (supply P) p (peeling l) (Real.exp l) T K) :
    Entry (supply P) T l N (4*(A+D)+K) := by
  intro p hp
  have hs := Arc.Scale.pos hn p
  have hw := Real.exp_pos l
  rcases le_total (Arc.Scale.price N p) 1 with h|h
  · have hh := Arc.of_point hw hn hD hm hr
      (hU (peeling l) le_rfl (by unfold radiusTime; linarith only [sq_nonneg (Real.exp l)])) hp h
    exact ((hV p hp).add hh hw hp (by positivity) (by positivity) ht he).mono hw (by positivity)
      (by linarith only [mul_nonneg hK hs.le])
  · exact (hT p).mono hw hK ((le_mul_of_one_le_right hK h).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hA,hD]) hs.le))

end PointCut
end Critical.Shield.Method

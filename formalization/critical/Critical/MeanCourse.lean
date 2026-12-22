import Critical.MeanPrefix
import Critical.MeanCrude
import Critical.MeanCap

/-! A common choice of tail constant for the prefix estimate and the
coarse estimate, expressed on the original mesh. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance meanCourseFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}


theorem restrict (h : MeanUpTo a P j x K e) (hi : i ≤ j) (hy : y ≤ x) :
    MeanUpTo a P i y K e :=
  ⟨fun l hl => h.past l (hl.trans_le hi),fun _ ht hs => h.through hi ht (hs.trans hy)⟩

theorem lifespan (h : AdmissibleRecord W φ q m L B J a) (hj : j < a.r.k)
    (hp : priorSafe a P j) (hx : x ∈ a.r.arc j) :
    x - a.r.logPoint 0 ≤ q.setup.loss.K*a.i.length := by
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  have hh (i : ℕ) (hi : i ≤ j+1) : (full b).logRadius i - (full b).logRadius 0 ≤ (i:ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hd := duration (full b) (j := i) (Nat.le_of_succ_le_succ hi)
      rw [Nat.cast_succ]
      linarith [ih (Nat.le_of_succ_le hi)]
  have he : a.r.logPoint 0 = (full b).logRadius 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    rfl
  rw [he]
  refine (sub_le_sub_right (full_arc (b := b) le_rfl hx).2 _).trans ((hh _ le_rfl).trans ?_)
  exact (Nat.cast_le.mpr hj).trans (a.r.count.trans
    (mul_le_mul_of_nonneg_left h.origin.start.low q.setup.loss.pos.le))

def SmoothBound (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x C : ℝ) : Prop :=
  value a P j x ≤ tiny a.i.length^249 ∧
  ∀ F : ℝ → ℝ, ContinuousOn F (Icc (a.r.logPoint 0) x) →
    (∀ i ≤ j, ∀ t ∈ a.r.arc i, t < x →
      weight a P i t + (level a P i t ^ 2 + level a P i t * value a P i t +
        (Real.exp t/Real.exp x)^2 * value a P i t ^ 2) ≤ F t) →
    value a P j x ≤ tiny a.i.length^505 + C * ∫ t in Ioc (a.r.logPoint 0) x, F t

theorem smooth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hm : m.Profiles)
    (hmv : MovingProbes m) (he : e.z ≤ 1) :
    ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ j < a.r.k, ∀ t ∈ a.r.arc j,
      priorSafe a P j → MeanUpTo a P j t K e → SmoothBound a P j t C := by
  obtain ⟨K,C,hK,hC,h⟩ := Track.mean_prefix W φ m L B J hm hmv e.strength e.top he e.rate
  obtain ⟨M,_,hh⟩ := Track.mean_crude W φ m (L+1) B hm hmv e.strength e.top he e.rate
  refine ⟨max K M,C,lt_max_of_lt_left hK,hC,?_⟩
  filter_upwards [h,hh] with N h₁ h₂
  intro a ha hr j hj t ht hp hl
  subst N
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  have hx := full_arc (b := b) le_rfl ht
  have he : courseField a j t = (full b).field j t := track_field (full b) hr.origin le_rfl hx
  have ho : a.r.logPoint 0 = (full b).logRadius 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    rfl
  constructor
  · rw [value,he]
    exact h₂ (full b) hr.origin rfl t hx (MeanUpTo.advance (b := b) hr.origin
      (hl.mono (le_max_right K M)))
  intro F hc hf
  rw [ho] at hc
  rw [value,he,ho]
  refine h₁ (full b) hr rfl t hx (MeanUpTo.advance (b := b) hr.origin
    (hl.mono (le_max_left K M))) F hc ?_
  intro i hi y hy hyt
  have hy' := Ioo_subset_Icc_self hy
  have hu := hf i hi y (scan_arc (b := b) hi hy') hyt
  have hw : courseField a i y = (full b).field i y := track_field (full b) hr.origin hi hy'
  simp only [weight,value,level,hw] at hu
  exact hu

end MeanPath
end Critical.Shield.Method

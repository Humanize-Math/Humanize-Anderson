import Critical.ScoreVisits

/-! Interlacing infinitely many counterexample families at disjoint
scales gives one method with a common tail estimate. Each table occurs
on arbitrarily small complete mesh intervals. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}


private theorem separate (r : ℕ → ℝ → ℝ) (hr : ∀ i w, 0 < w → 0 < r i w) :
    ∃ b : ℕ → ℝ, (∀ i, 0 < b i) ∧ ∀ i j, i < j → b j < r i (b i) := by
  let b : ℕ → ℝ := Nat.rec 1 (fun i z => min z (r i z)/2)
  have hp (i) : 0 < b i := by
    induction i with
    | zero => exact zero_lt_one
    | succ i ih => exact half_pos (lt_min ih (hr _ _ ih))
  have hm : Antitone b := by
    apply antitone_nat_of_succ_le
    intro i
    change min (b i) (r i (b i))/2 ≤ b i
    linarith only [min_le_left (b i) (r i (b i)),hp i]
  refine ⟨b,hp,?_⟩
  intro i j h
  refine (hm (show i+1 ≤ j from h)).trans_lt ?_
  change min (b i) (r i (b i))/2 < r i (b i)
  linarith only [min_le_right (b i) (r i (b i)),hr i _ (hp i)]

theorem interlace (m : Method q.setup) (f : ℕ → ℝ → Probes)
    (tests : (ℝ → Probes) → ℕ → ℕ → Prop)
    (h : ∀ i n : ℕ, ∀ b : ℝ, 0 < b → ∃ a : ℝ, 0 < a ∧
      ∀ g, EqOn (f i) g (Icc a b) → tests g i n)
    (hm : ∀ i, MovingProbes ({m with probes := f i} : Method q.setup))
    (hl : ∀ i, ∀ᶠ w : ℝ in 𝓝[>] 0, ({m with probes := f i} : Method q.setup).Localized w 1 K) :
    ∃ g : ℝ → Probes, MovingProbes ({m with probes := g} : Method q.setup) ∧
      ({m with probes := g} : Method q.setup).Profiles ∧ ∀ i n, tests g i n := by
  classical
  let k (i : ℕ) := (Nat.unpair i).1
  have he (i : ℕ) (b : ℝ) : ∃ a c : ℝ, 0 < a ∧ c ≤ b ∧
      (∀ w ∈ Icc a c, ({m with probes := f (k i)} : Method q.setup).Localized w 1 K) ∧
      ∀ g, EqOn (f (k i)) g (Icc a c) → tests g (k i) (Nat.unpair i).2 ∨ b ≤ 0 := by
    rcases le_or_gt b 0 with hb|hb
    · exact ⟨1,b,zero_lt_one,le_rfl,fun x hx => False.elim
        (by linarith only [hx.1,hx.2,hb]),fun _ _ => Or.inr hb⟩
    obtain ⟨d,hd,hu⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hl (k i)))
    let c := min b (d/2)
    obtain ⟨a,ha,h₀⟩ := h (k i) (Nat.unpair i).2 c (lt_min hb (half_pos hd))
    refine ⟨a,c,ha,min_le_left _ _,?_,fun g hg => Or.inl (h₀ g hg)⟩
    rintro w ⟨hx,hy⟩
    have hw := ha.trans_le hx
    refine hu ?_ hw
    · rw [Real.dist_eq,sub_zero,abs_of_pos hw]
      exact hy.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hd))
  choose a c ha hc hh ht using he
  obtain ⟨b,hb,hb'⟩ := separate a (fun i w _ => ha i w)
  let U i := Icc (a i (b i)) (c i (b i))
  have hd {w : ℝ} {i j : ℕ} (hi : w ∈ U i) (hj : w ∈ U j) : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (not_le.mpr (hb' _ _ h) (hi.1.trans (hj.2.trans (hc _ _))))
    · exact h
    · exact False.elim (not_le.mpr (hb' _ _ h) (hj.1.trans (hi.2.trans (hc _ _))))
  let g (w : ℝ) := if h : ∃ i, w ∈ U i then f (k h.choose) w else f 0 w
  have hg (i : ℕ) : EqOn (f (k i)) g (U i) := by
    intro w hw
    have ht : ∃ j, w ∈ U j := ⟨i,hw⟩
    unfold g
    rw [dif_pos ht,hd ht.choose_spec hw]
  refine ⟨g,?_,⟨1,K,zero_lt_one,?_⟩,?_⟩
  · intro w hw
    change ∀ i y z, (g w).p i (y+z) = torusTranslationIsometry z ((g w).p i y)
    by_cases h : ∃ i, w ∈ U i
    · rw [← hg _ h.choose_spec]
      exact hm _ w hw
    unfold g
    rw [dif_neg h]
    exact hm 0 w hw
  · filter_upwards [hl 0] with w h₀
    by_cases h : ∃ i, w ∈ U i
    · unfold Localized
      simp only
      rw [← hg _ h.choose_spec]
      exact hh _ _ w h.choose_spec
    unfold Localized
    simp only
    unfold g
    rw [dif_neg h]
    exact h₀
  · intro i n
    have hd := (ht (Nat.pair i n) _ g (hg _)).resolve_right (not_le.mpr (hb _))
    simpa only [k,Nat.unpair_pair] using hd

end Critical.Shield.Alarm.Selection


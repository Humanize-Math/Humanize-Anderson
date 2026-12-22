import Critical.AlarmMaskResidue

/-! A summable control on each charge in its own time unit suffices
for replacement by the marked inverse. The insertion series is not
assumed to converge uniformly in depth before multiplying by time. -/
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


namespace Series

def Charges (x : Series v z) (d : ℕ) (f : EuclideanRealL2) : Prop :=
  ∃ r : ℕ → ℝ, Summable r ∧ ∀ i : ℕ, ∀ᶠ n in atTop,
    ((x.track n).level (d+i+1)).s*‖(x.track n).cell d i f‖ ≤ r i

variable {x : Series v z} {a : TestingScale (windows v z)}

theorem Charges.vanish (hc : x.Charges d f) (b : x.Aligned d a) :
    Tendsto (fun p => ∑ i ∈ Finset.range p.1, a.τ p*‖(x.track p.2).cell d i f‖)
      rareIteratedLimit (𝓝 0) := by
  obtain ⟨r,hr,hb⟩ := hc
  let V (i : ℕ) (p : ℕ × ℕ) := a.τ p*‖(x.track p.2).cell d i f‖
  have ht (i : ℕ) : Tendsto (V i) rareIteratedLimit (𝓝 0) := by
    let G := (1+q.setup.g)^(d+i+1)
    have hg : 0 < G := pow_pos (add_pos zero_lt_one q.setup.ratio) _
    have hy := a.small.mul_const (G*r i)
    rw [zero_mul] at hy
    refine squeeze_zero' (.of_forall fun p => mul_nonneg (a.positive p).le (norm_nonneg _))
      ((iterated_second.eventually (hb i)).mono fun p hp => ?_) hy
    have hh := (x.track p.2).bottom (d+i+1)
    rw [inv_mul_le_iff₀ hg] at hh
    have hh' := mul_le_mul_of_nonneg_right hh (norm_nonneg ((x.track p.2).cell d i f))
    rw [mul_assoc G] at hh'
    have h₀ := hh'.trans (mul_le_mul_of_nonneg_left hp hg.le)
    have hd : 0 < (v p.2).time := (windows v z p.2).pos
    change a.τ p*‖(x.track p.2).cell d i f‖ ≤ a.τ p/(v p.2).time*(G*r i)
    exact le_trans (by rw [← mul_assoc,div_mul_cancel₀ _ hd.ne'])
      (mul_le_mul_of_nonneg_left h₀ (div_pos (a.positive p) hd).le)
  have he : ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖V i p‖ ≤ r i := by
    refine Filter.eventually_curry_iff.mpr (.of_forall fun j => ?_)
    have hh : ∀ᶠ n in atTop, ∀ i ∈ Finset.range j,
        ((x.track n).level (d+i+1)).s*‖(x.track n).cell d i f‖ ≤ r i :=
      (Finset.eventually_all _).mpr fun i _ => hb i
    filter_upwards [hh] with n hn i hi
    have ht : a.τ (j,n) = ((x.track n).level (d+j)).s := b.time _
    have hs : a.τ (j,n) ≤ ((x.track n).level (d+i+1)).s := by
      rw [ht,Track.exact_time,Track.exact_time]
      exact (v n).p.r.increasing (Nat.succ_le_succ (Nat.sub_le_sub_left
        (show d+i+1 ≤ d+j by omega) _))
        ((Nat.succ_le_succ (Nat.sub_le _ _)).trans (v n).inside)
    unfold V
    rw [Real.norm_of_nonneg (mul_nonneg (a.positive _).le (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (hn i (Finset.mem_range.mpr hi))
  simpa only [tsum_zero] using dominated_cells (a := V) (g := fun _ => 0) ht ⟨r,hr,he⟩

theorem Aligned.strong (b : x.Aligned d a)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hg : Matrices v)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hc : x.Charges d f) :
    Tendsto (fun p => ((x.track p.2).u d f:UnitTorusL2) - x.distorted d a false p (x.R d f))
      rareIteratedLimit (𝓝 0) := by
  let D := 10*q.setup.δ
  have hm := (((a.small.mul_const ((1+D⁻¹)*‖f‖)).add (hc.vanish b)).add
    (x.reserve hr hg a d f (b.frozen hj)).norm).const_mul D⁻¹
  rw [zero_mul,zero_add,norm_zero,zero_add,mul_zero] at hm
  have ht : Tendsto (fun p => ((x.track p.2).u d f:UnitTorusL2) -
      x.inverseLift d p (x.R d f)) rareIteratedLimit (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (fun _ => norm_nonneg _) (fun p => ?_) hm)
    rw [b.time p]
    exact (x.track p.2).normalized_loss (hr p.2) d p.1 f _
  have hh := ht.sub (b.approx hr (x.R d f))
  rw [sub_zero] at hh
  exact hh.congr' (.of_forall fun p => sub_sub_sub_cancel_right _ _ _)

end Series
end Critical.Shield.Alarm

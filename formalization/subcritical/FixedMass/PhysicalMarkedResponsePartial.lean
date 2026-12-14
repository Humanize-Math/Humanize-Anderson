import FixedMass.PhysicalMarkedResponseCovariance

/-! Marked response estimate through the terminal partial interval
with the last physical screening prefix kept fixed. -/

open Function MeasureTheory Set
open scoped BigOperators FixedMass Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem marked_response_reference_of_covariance_partial_le (n : ℕ) {time : ℕ → ℝ} {T : ℝ}
    (hMon : Monotone time) (hZero : time 0=0) (hnT : time n ≤ T)
    {g κ D J : ℝ} (hκ : 0 < κ) (hMargin : κ ≤ 1-rgCoefficient*g^2*T)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (b j E : ℕ → ℝ → ℂ) :
    let next (i : ℕ) := if i=n then T else time (i+1)
    (∀ i ≤ n, ContinuousOn (b i) (Icc (time i) (next i))) →
    (∀ i ≤ n, ContinuousOn (j i) (Icc (time i) (next i))) →
    (∀ i ≤ n, IntervalIntegrable (E i) volume (time i) (next i)) →
    (∀ i ≤ n, ∀ s ∈ Ioo (time i) (next i),
      HasDerivAt (j i) (2*(heatContractionConstant:ℂ)*b i s*j i s+E i s) s) →
    (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), ‖b i s-(g^2/(1-rgCoefficient*g^2*s):ℝ)‖ ≤ D) →
    (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), ‖j i s‖ ≤ J) →
    ‖j n T-((1-rgCoefficient*g^2*T)^(-(1/4:ℝ)):ℝ)‖ ≤ κ^(-(1/4:ℝ))*
      (‖j 0 0-1‖+((∑ i ∈ Finset.range n, ∫ s in (time i)..(time (i+1)),‖E i s‖)+
        ∫ s in (time n)..T,‖E n s‖)+(∑ i ∈ Finset.range n, ‖j (i+1) (time (i+1))-j i (time (i+1))‖)+
        2*heatContractionConstant*D*J*T) := by
  intro next hb hj hI hDiff hCov hBound
  let t (i : ℕ) := if i≤n then time i else T
  let k (i : ℕ) := min i n
  let b' := b ∘ k
  let j' := j ∘ k
  let E' := E ∘ k
  have ht (i : ℕ) (hi : i≤n) : t i = time i := if_pos hi
  have hk (i : ℕ) (hi : i≤n) : k i = i := min_eq_left hi
  have htNext (i : ℕ) (hi : i≤n) : t (i+1) = next i := by
    rcases hi.lt_or_eq with hi' | hi'
    · rw [ht (i+1) (Nat.succ_le_of_lt hi')]
      exact (if_neg hi'.ne).symm
    · subst i
      simp [t,next]
  have hMon' : Monotone t := by
    intro a b hab
    by_cases hbn : b≤n
    · rw [ht a (hab.trans hbn),ht b hbn]
      exact hMon hab
    · by_cases han : a≤n
      · rw [ht a han]
        change time a ≤ if b≤n then time b else T
        rw [if_neg hbn]
        exact (hMon han).trans hnT
      · simp only [t,if_neg han,if_neg hbn,le_refl]
  have hZero' : t 0=0 := (ht 0 (Nat.zero_le n)).trans hZero
  have hT : t (n+1)=T := by simp [t]
  have hMargin' : κ ≤ 1-rgCoefficient*g^2*t (n+1) := by rwa [hT]
  have hRes := marked_response_reference_of_covariance_le (n+1) hMon' hZero' hκ hMargin' hD hJ b' j' E'
    (fun i hi => by
      have h := Nat.le_of_lt_succ hi
      simpa only [b',Function.comp_apply,hk i h,ht i h,htNext i h] using hb i h)
    (fun i hi => by
      have h := Nat.le_of_lt_succ hi
      simpa only [j',Function.comp_apply,hk i h,ht i h,htNext i h] using hj i h)
    (fun i hi => by
      have h := Nat.le_of_lt_succ hi
      simpa only [E',Function.comp_apply,hk i h,ht i h,htNext i h] using hI i h)
    (fun i hi s hs => by
      have h := Nat.le_of_lt_succ hi
      simp only [ht i h,htNext i h] at hs
      simpa only [j',b',E',Function.comp_apply,hk i h] using hDiff i h s hs)
    (fun i hi s hs => by
      have h := Nat.le_of_lt_succ hi
      simp only [ht i h,htNext i h] at hs
      simpa only [b',Function.comp_apply,hk i h] using hCov i h s hs)
    (fun i hi s hs => by
      have h := Nat.le_of_lt_succ hi
      simp only [ht i h,htNext i h] at hs
      simpa only [j',Function.comp_apply,hk i h] using hBound i h s hs)
  have hSumE :
      (∑ i ∈ Finset.range (n+1), ∫ s in (t i)..(t (i+1)),‖E' i s‖) =
        (∑ i ∈ Finset.range n, ∫ s in (time i)..(time (i+1)),‖E i s‖)+
        ∫ s in (time n)..T,‖E n s‖ := by
    rw [Finset.sum_range_succ,hT,ht n le_rfl]
    simp only [E',Function.comp_apply,hk n le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := Nat.le_of_lt (Finset.mem_range.mp hi)
    have h' := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    rw [ht i h,ht (i+1) h',hk i h]
  have hSumJ :
      (∑ i ∈ Finset.range (n+1), ‖j' (i+1) (t (i+1))-j' i (t (i+1))‖) =
        ∑ i ∈ Finset.range n, ‖j (i+1) (time (i+1))-j i (time (i+1))‖ := by
    rw [Finset.sum_range_succ,hT]
    simp only [j',Function.comp_apply,hk n le_rfl,k,min_eq_right (Nat.le_succ n),sub_self,norm_zero,add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := Nat.le_of_lt (Finset.mem_range.mp hi)
    have h' := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    simp only [min_eq_left h,min_eq_left h',ht (i+1) h']
  rw [hSumE,hSumJ,hT] at hRes
  simpa only [j',Function.comp_apply,k,min_eq_right (Nat.le_succ n),Nat.zero_min] using hRes

end FixedMass

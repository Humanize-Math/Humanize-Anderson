import Critical.MeanLeft
import Critical.MeanCrossing
import Critical.JointPeelInduction

/-! Continuation on the current arc uses only safety on earlier
arcs. The final post-insertion face is paid by the jump estimate. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance meanStepFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open PointCut

theorem on_arc (hr : AdmissibleRecord W φ q m L B J a) (hj : j < a.r.k)
    (hx : x ∈ a.r.arc j) (hp : priorSafe a P j)
    (h₀ : total a P j (a.r.logPoint j) ≤ goal a)
    (hs : ∀ t ∈ Icc (a.r.logPoint j) x,
      (∀ s ∈ Icc (a.r.logPoint j) t, FirstAt a P j s) → total a P j t ≤ goal a/4) :
    FirstAt a P j x := by
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  let V := (full b).field j ∘ (full b).clipTime j
  have hw : Windowed V := ((full b).partial_segment hr.origin le_rfl).value
  have he (t : ℝ) (ht : t ∈ a.r.arc j) : total a P j t = twoTimes (supply P) V t t := by
    have hu := full_arc (b := b) le_rfl ht
    have hf : courseField a j t = (full b).field j t := track_field (full b) hr.origin le_rfl hu
    have hh : (full b).clipTime j t = t := fixTime_same hu
    change radiusTime t * loadAt (supply P) (courseField a j t) 1 t =
      radiusTime t * loadAt (supply P) ((full b).field j ((full b).clipTime j t)) 1 t
    rw [hf,hh]
  change total a P j x ≤ goal a
  rw [he x hx]
  rw [he _ (a.r.arc_left j)] at h₀
  refine crossing hx.1 (twoTimes (supply P) V) (cont_left (supply P) hw) (mono_right (supply P) hw) h₀ ?_
  intro t ht h
  rw [← he t ⟨ht.1,ht.2.trans hx.2⟩]
  refine (hs t ht ?_).trans_lt (by linarith only [goal_pos a])
  intro s hu
  change total a P j s ≤ goal a
  rw [he s ⟨hu.1,hu.2.trans (ht.2.trans hx.2)⟩]
  exact h s hu

theorem first_step (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : m.Profiles) (hmv : MovingProbes m) (he : e.z ≤ 1)
    (h : Covariance W φ m L B J (rates.height φ β J) e) :
    FirstStep W φ m L B J rates e := by
  obtain ⟨K,hK,hs⟩ := strict W φ m L B J _ hm hmv he h
  refine ⟨K,hK,?_⟩
  unfold During at hs
  filter_upwards [hs,seed W φ m L B J hm,post_cost W φ m (L+1) B hm,
    eventually_ge_atTop (1:ℝ),tiny_margins (2*1)] with N hu hi hd hn hq
  intro a ha hr g A j hj x hx hc hp past hcur
  subst N
  have hg := goal_pos a
  have hold (i : ℕ) (hil : i < j) (s : ℝ) (hs : s ∈ a.r.arc i) :
      MeanBound a P i s g ∧ PeelPoints a P i s e.f e.z K e.c :=
    ⟨⟨(past.orders i hil s hs).first⟩,past.peel i hil s hs⟩
  have h₀ : total a P j (a.r.logPoint j) ≤ goal a := by
    cases j with
    | zero => exact (hi a rfl hr).trans (by linarith only [hg])
    | succ i =>
      have hpre : MeanUpTo a P i (a.r.logPoint (i+1)) K e :=
        ⟨fun l hl => hold l (hl.trans (Nat.lt_succ_self _)),fun s hs _ => hold i
          (Nat.lt_succ_self _) s hs⟩
      have hh := hu a rfl hr i hj _ (a.r.arc_right i)
        (earlier hc (Nat.le_succ _) (a.r.arc_right i) hx.1)
        (fun l hl => hp l (hl.trans (Nat.lt_succ_self _))) hpre
      exact (hd a rfl hr.origin i hj hp).trans ((add_le_add hh (jump_size hr hn hq)).trans
        (by linarith only [hg]))
  rcases hj.eq_or_lt with rfl|hj
  · rw [a.r.last_arc,mem_singleton_iff] at hx
    subst x
    exact h₀
  refine on_arc hr hj hx hp h₀ ?_
  intro t ht ht'
  have hy : t ∈ a.r.arc j := ⟨ht.1,ht.2.trans hx.2⟩
  refine hu a rfl hr j hj t hy (earlier hc le_rfl hy ht.2) hp ⟨hold,?_⟩
  intro s hs hst
  have hf := ht' s ⟨hs.1,hst⟩
  exact ⟨⟨hf⟩,hcur s hs (hst.trans ht.2) hf⟩

end MeanPath
end Critical.Shield.Method

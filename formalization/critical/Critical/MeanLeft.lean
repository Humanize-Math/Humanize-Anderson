import Critical.MeanOutgoing

/-! Initial and post-insertion faces, including the final singleton. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance meanLeftFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open OffBall.Source OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}


theorem post_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      a.Origin W φ L B → ∀ j < a.r.k, priorSafe a P (j+1) →
      let X := a.r.logPoint (j+1)
      total a P (j+1) X ≤
        total a P j X + N⁻¹ := by
  filter_upwards [outgoing_charge_one W φ m L B hm] with N hn
  intro a ha ho j hj hp X
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i (hi.trans (Nat.lt_succ_self _))).safe⟩
  have he : X = OffBall.Source.decision b := by
    unfold X
    rw [Mesh.logPoint,min_eq_left hj]
    rfl
  rw [he]
  exact hn (v := b) ho ha (hp j (Nat.lt_succ_self _)).safe


theorem seed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a → total a P 0 (a.r.logPoint 0) ≤ goal a/4 := by
  obtain ⟨C,hC,h⟩ := Track.mean_seed_height W φ m L B J
  obtain ⟨K,κ,hK,hκ,ht⟩ := scan_one W φ m (L+1) B hm
  filter_upwards [h,ht,tiny_margins (2*1), Spread.weighted_one hK hC hκ
    (by decide : 505+5 ≤ 512) (by decide)] with N hm ht hs hw
  intro a ha hr
  subst N
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,0,hr.steps,(a.r.tiles 0).label 0,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have he : a.r.logPoint 0 = (full b).logRadius 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    rfl
  have hx := full_arc (b := b) le_rfl (a.r.arc_left 0)
  rw [he] at hx
  have hf : courseField a 0 ((full b).logRadius 0) = (full b).field 0 ((full b).logRadius 0) :=
    track_field (full b) hr.origin le_rfl hx
  rw [total,he,hf]
  have hq := quarter hr.corridor hs
  rw [one_mul] at hq
  exact (hw (ht hr.origin rfl (full b) 0 le_rfl _ hx) (hm (full b) hr rfl)).trans hq

theorem jump_size (hr : AdmissibleRecord W φ q m L B J a) (hn : 1 ≤ a.i.length)
    (hs : 2*1*tiny a.i.length ≤ 1/2) : a.i.length⁻¹ ≤ goal a/4 := by
  have hq := quarter hr.corridor hs
  rw [one_mul] at hq
  exact (inv_small hn).trans hq

end MeanPath
end Critical.Shield.Method

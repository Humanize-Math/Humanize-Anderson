import Critical.JointCellPulse
import PaperAlignment.ShapePalette

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open TwoLoop.Return.FinitePart
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance segPostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}


theorem segment_post_supply (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ H γ : ℝ, 0 ≤ H ∧ 0 < γ ∧ ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m},
      a.Origin W (segment φ χ t₀ ht₀) L B → a.i.length = l → ∀ j < a.r.k,
      ∀ {x : ℝ}, radiusTime x = a.r.t (j+1) →
      Nonempty (Post a j x) ∧ HasTape W (segment φ χ t₀ ht₀) m a j (Real.exp x) H γ
        (raw (Force.peeling x) ∘ courseField a (j+1) x) := by
  obtain ⟨H,γ,hH,hγ,hh⟩ := Collar.post_snapshots_local m hm (by norm_num : (0:ℝ) < 1/16) (1/16)
  obtain ⟨D,hD⟩ := eventually_atTop.1 hh
  refine ⟨H,γ,hH,hγ,?_⟩
  filter_upwards [eventually_ge_atTop (2*D)] with l hl
  intro t₀ ht₀ a ho he j hj x hx
  have hn := ho.high
  have hv := ho
  obtain ⟨N,i,c,ξ,G,hG,hn',r,_,start,hd',hc,_,rfl⟩ := ho
  change i.length = l at he
  change i.length ≤ 2*N at hn
  change j < r.k at hj
  change radiusTime x = r.t (j+1) at hx
  have ht : 4*(radiusTime x/16) ≤ 1 := by rw [hx]; linarith only [r.unit _ hj]
  have h₀ : 1/16*(Real.exp x)^2 = radiusTime x/16 := by unfold radiusTime; ring
  obtain ⟨p,hp,hprep,hF,hdec⟩ := hD N (by linarith only [hn,hl,he]) i r hG hn' start.low
    start.hl start.hb hc hd' j hj (Real.exp_pos x) hx (Force.peeling x) h₀.le h₀.ge ht
  let d := matrixKinetic G hG
  let A := matrixHeat G hG
  let b := physical W (segment φ χ t₀ ht₀) m L B N i c ξ hG hn' r
  let T := m.data W (segment φ χ t₀ ht₀) i r j
  have ref (k : ℕ) : (b.pre k).ref = d :=
    (m.rule W r A ⌊i.length⌋₊).principal r hn' (sample (segment φ χ t₀ ht₀) (Seed.copy W 0) B i c d) k
  have eq (z : Space Ω) : (p (T z)).U = (b.pre (j+1)).V z := by
    rw [hp]
    exact m.same_potential W (segment φ χ t₀ ht₀) i r B c d A hn' j z j le_rfl (fun _ => true)
  let k : Post b j x := ⟨fun z => p (T z),(ref _).trans (ref 0).symm,eq,fun z => hprep (T z)⟩
  refine ⟨⟨k⟩,_,hF,hdec,?_⟩
  funext z
  exact congrArg (raw (Force.peeling x)) (k.field hv z)

end Critical.Shield.Alarm.OffBall.Source
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segPulseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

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
variable {i : ℕ}


theorem segment_pulse_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m},
      a.Origin W (segment φ χ t₀ ht₀) L B → a.i.length = n → ∀ i < a.r.k, priorSafe a P (i+1) →
      ∀ k, PointPrice (supply P) (pulseField a i) (Real.exp (a.r.logPoint (i+1))) n C k := by
  obtain ⟨_,_,_,_,hp⟩ := segment_post_supply W φ χ m L B hm
  obtain ⟨_,_,hi⟩ := incoming_slots q
  obtain ⟨C,hC,h⟩ := jump_price q
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,hi,h] with n hp' hi' h'
  intro t₀ ht₀ a ho ha i hj hs k
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,i,hj,(a.r.tiles i).label 0,fun j h => (hs j (h.trans (Nat.lt_succ_self _))).safe⟩
  have he : a.r.logPoint (i+1) = Source.decision b := by
    rw [Mesh.logPoint,min_eq_left hj]
    rfl
  obtain ⟨⟨p⟩,_⟩ := hp' ht₀ ho ha i hj (decision_time b)
  have he' : pulseField a i = deltaField b := by
    unfold pulseField
    rw [he,show courseField a i (Source.decision b) = incoming b from
      track_field (full b) ho (le_refl i) (at_decision b)]
    rfl
  rw [he,he']
  intro t ht
  exact h' (v := b) ho ha (hs i (Nat.lt_succ_self i)).safe (hi' (v := b) ho ha).2 p k ht

theorem segment_pulse_tape (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ H γ : ℝ, 0 ≤ H ∧ 0 < γ ∧ ∀ᶠ n in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m},
      a.Origin W (segment φ χ t₀ ht₀) L B → a.i.length = n → ∀ i, i+1 < a.r.k → priorSafe a P (i+1) →
      let w := Real.exp (a.r.logPoint (i+1))
      ∀ {t : ℝ} (ht : 0 < t), t = w^2/8 →
      HasTape W (segment φ χ t₀ ht₀) m a (i+1) w H γ (Source.raw ht ∘ pulseField a i) := by
  obtain ⟨H,γ,N,hH,hγ,h⟩ := Scan.segment_tape_changes (L := L) (B := B) W φ χ m hm
  refine ⟨H,γ,hH,hγ,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro t₀ ht₀ a ho ha i hj hs w t ht he
  subst t
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,i+1,hj,(a.r.tiles (i+1)).label 0,fun j h => (hs j h).safe⟩
  let r := full b
  have hi : i < r.k := Nat.lt_succ_self _
  have hx : a.r.logPoint (i+1) = r.logRadius (i+1) := by
    rw [Mesh.logPoint,min_eq_left hj.le]
    rfl
  have h₀ : courseField a i (a.r.logPoint (i+1)) = r.field i (r.logRadius (i+1)) := by
    rw [hx,track_field r ho hi.le (r.incoming hi)]
  have h₁ : courseField a (i+1) (a.r.logPoint (i+1)) = r.field (i+1) (r.logRadius (i+1)) := by
    rw [hx,track_field r ho hi (r.outgoing hi)]
  have heq : Source.raw ht ∘ pulseField a i = changeAt r i := by
    funext z
    ext ⟨u,v⟩
    simp only [Function.comp_apply,Scan.changeAt,ContinuousMap.sub_apply,Source.raw,ContinuousMap.coe_mk,
      pulseField,h₀,h₁,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right,
      Complex.sub_re]
    unfold w
    simp only [hx]
  rw [heq,show w = crossRadius b.p.r i from (congrArg Real.exp hx).trans (jump_radius r hi)]
  exact h ht₀ ho (by rw [ha]; exact hn) r i hi

end PointCut
end Critical.Shield.Method

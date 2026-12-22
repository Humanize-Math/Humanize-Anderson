import Critical.JointOffJumpMoments

/-! Common tape representatives of the two heat tests at a jump.
The earlier field is pulled back by deleting the last jitter. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {H b w : ℝ} {j : ℕ}

def shorten (u : Tape (j+1)) : Tape j := fun i => u i.castSucc

theorem shorten_measurable : Measurable (shorten (j := j)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem Local.prior {K : Tape j → Test} (h : Local K w H b) :
    Local (K ∘ shorten) w H b :=
  ⟨fun u => h.decay (shorten u),fun R hr z u v hm =>
    h.near R hr z (shorten u) (shorten v) (fun i => hm i.castSucc)⟩

theorem Local.sub {K F : Tape j → Test} (h : Local K w H b) (g : Local F w H b) :
    Local (fun u => K u - F u) w (2*H) b := by
  constructor
  · intro u x y
    exact (abs_sub _ _).trans ((add_le_add (h.decay u x y) (g.decay u x y)).trans_eq (by ring))
  intro R hr z u v he x y hx hy
  simp only [ContinuousMap.sub_apply]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (h.near R hr z u v he x y hx hy)
    (g.near R hr z u v he x y hx hy)).trans_eq (by ring))

def HasTape (p : Course (Space Ω) m) (j : ℕ) (w H b : ℝ) (U : Space Ω → Test) :=
  ∃ K : Tape j → Test, Measurable (joint K) ∧ Local K w H b ∧ U = K ∘ m.data W φ p.i p.r j

theorem HasTape.difference {p : Course (Space Ω) m} {U V : Space Ω → Test}
    (hu : HasTape W φ m p (j+1) w H b U) (hv : HasTape W φ m p j w H b V) :
    HasTape W φ m p (j+1) w (2*H) b (fun z => U z - V z) := by
  obtain ⟨K,hK,hl,rfl⟩ := hu
  obtain ⟨F,hF,hg,rfl⟩ := hv
  refine ⟨fun u => K u - F (shorten u),?_,hl.sub hg.prior,rfl⟩
  exact hK.sub (hF.comp (measurable_fst.prodMk (shorten_measurable.comp measurable_snd)))

theorem tape_sources {α : ℝ} (h : m.Profiles) (hα : 0 < α) (σ : ℝ) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {t : ℝ} (ht : 0 < t), α*(Real.exp x)^2 ≤ t → t ≤ σ*(Real.exp x)^2 → 4*t ≤ 1 →
      HasTape W φ m v.p j (Real.exp x) H b (raw ht ∘ r.field j x) := by
  obtain ⟨H,b,hH,hb,hh⟩ := Collar.snapshots_local m h hα σ
  obtain ⟨D,hD⟩ := eventually_atTop.1 hh
  refine ⟨H,b,2*D,hH,hb,?_⟩
  intro s v ho hlen r j hj x hx t ht ht₁ ht₂ ht₃
  obtain ⟨h₁,h₂⟩ := interval m r hj hx
  have hj' := (hj.trans r.prior).trans_lt v.inside
  let e (z) := Classical.choice (r.exists_field ho.regular hj hx z)
  have he (z) : r.field j x z =
      -(v.p.pre j).V z + (v.p.pre j).V z * (e z).R * (v.p.pre j).V z := by
    have hu := r.field_eq j x z
    rw [min_eq_left hj] at hu
    exact hu (e z)
  generalize hV : r.field j x = V at he ⊢
  let b := e
  generalize he' : e = e' at he
  clear b he' e
  have hn := ho.high
  generalize hp : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,start,hd',hm,_,rfl⟩ := ho
  change 2*D ≤ i.length at hlen
  change i.length ≤ 2*N at hn
  obtain ⟨p,hp',hF,hdec⟩ := hD N (by linarith only [hn,hlen]) i u hG hn' start.low
    start.hl start.hb hm hd' j hj' (Real.exp_pos x) h₁ h₂ ht ht₁ ht₂ ht₃
  refine ⟨_,hF,hdec,?_⟩
  funext z
  exact congrArg (raw ht) ((he z).trans (snapshot_match i m u B c hn' j W φ p hp' z (e' z)))

theorem tape_changes (h : m.Profiles) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) (j : ℕ), j < r.k →
      HasTape W φ m v.p (j+1) (crossRadius v.p.r j) H b (changeAt r j) := by
  obtain ⟨H,b,N₀,hH,hb,hh⟩ := tape_sources (L := L) (B := B) W φ m h (by norm_num : (0:ℝ)<1/8) (1/8)
  refine ⟨2*H,b,N₀,by positivity,hb,?_⟩
  intro s v ho hl r j hj
  let x := r.logRadius (j+1)
  have h₀ : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  have ht : 4*(radiusTime x/8) ≤ 1 := by
    have hi := (interval m r hj.le (r.incoming hj)).2.trans (v.p.r.unit _ ((hj.trans_le r.prior).trans v.inside))
    change (Real.exp x)^2 ≤ 1 at hi
    unfold radiusTime
    linarith only [hi]
  rw [← jump_radius r hj]
  exact HasTape.difference W φ m
    (hh ho hl r (j+1) hj x (r.outgoing hj) (Force.eighth x) h₀.le h₀.ge ht)
    (hh ho hl r j hj.le x (r.incoming hj) (Force.eighth x) h₀.le h₀.ge ht)

end Critical.Shield.Alarm.OffBall.Source

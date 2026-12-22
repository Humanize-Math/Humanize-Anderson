import Critical.AlarmFluxPictures
import Critical.AlarmFluxSamples
import Critical.JointScanJumps

/-! Common tape representatives of the two marked readings at a
screening step. The incoming reading does not see the last coordinate. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
section
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


def J (_r : Scan.Track v) (j : ℕ) (x : ℝ) (z : Space Ω) := Flux.field v j true x z

def sample {t : ℝ} (ht : 0 < t) (r : Scan.Track v) (j : ℕ) (x : ℝ) (z : Space Ω) : Test :=
  (radiusTime x)⁻¹ • raw ht (J r j x z)

theorem J_eq (r : Scan.Track v) (h : v.p.Origin W φ L B) {z : Space Ω}
    (p : Stage v.p.a ((v.p.pre j).A z) (radiusTime x) (10*q.setup.δ)) :
    J r j x z = (1-(v.p.pre j).V z*p.R)*(1-p.R*(v.p.pre j).V z) := by
  change (1 + Flux.field v j false x z * Flux.K v x) *
    (1 + Flux.K v x * Flux.field v j false x z) = _
  rw [(Flux.factors h p).1,(Flux.factors h p).2]

def changeAt (r : Scan.Track v) (j : ℕ) (z : Space Ω) : Test :=
  let x := r.logRadius (j+1)
  sample (Force.eighth x) r (j+1) x z - sample (Force.eighth x) r j x z
end

section
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N τ n δ : ℝ} {s : Setup β}
  (i : Cutoff) (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) {d : Kinetic} {a : RealAxis.HeatSymbol} (hn : 0 < n) (j : ℕ)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
theorem product_match {t : ℝ} (p : Tape j → Medium a d t δ)
    (hu : ∀ u, (p u).U = (m.startAt i r B c d a hn j j).V u)
    (z : Space Ω) (b : Stage a ((m.live W φ i r B c d a hn j).start.A z) t δ) :
    let V := (m.live W φ i r B c d a hn j).start.V z;
    (1-V*b.R)*(1-b.R*V) = product (p (m.data W φ i r j z)) := by
  intro V
  let u := m.data W φ i r j z
  have he : (p u).U = V := by
    rw [hu]
    unfold V u
    cases j with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ i r B c d a hn (k+1) z k (Nat.le_succ k) (fun _ => true)
  have he' := snapshot_inverse (z := u) (m.startAt i r B c d a hn j j) (p u)
    (m.base_ref i r B c d a hn j j) (hu u)
  unfold u at he'
  rw [m.same_start W φ i r B c d a hn j j le_rfl z] at he'
  have hr : b.R = (p u).step.R := b.eqn.unique he'
  change (1-V*b.R)*(1-b.R*V) = product (p u)
  rw [product,← he,hr]

end

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {T : ℝ}


theorem tape_sources {α : ℝ} (h : m.Profiles) (hα : 0 < α) (σ : ℝ) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {t : ℝ} (ht : 0 < t), α*(Real.exp x)^2 ≤ t → t ≤ σ*(Real.exp x)^2 → 4*t ≤ 1 →
      HasTape W φ m v.p j (Real.exp x) H b (fun z => sample ht r j x z) := by
  obtain ⟨H,b,hH,hb,hh⟩ := Mark.snapshots_local m h hα σ
  obtain ⟨D,hD⟩ := eventually_atTop.1 hh
  refine ⟨H,b,2*D,hH,hb,?_⟩
  intro s v ho hlen r j hj x hx t ht ht₁ ht₂ ht₃
  obtain ⟨h₁,h₂⟩ := r.interval hx
  have hj' := (hj.trans r.prior).trans_lt v.inside
  let e (z) := Classical.choice (r.exists_field ho.regular hj hx z)
  have he (z) : J r j x z =
      (1-(v.p.pre j).V z * (e z).R) * (1-(e z).R * (v.p.pre j).V z) :=
    J_eq r ho (e z)
  unfold sample
  generalize hV : J r j x = V at he ⊢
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
  exact congrArg (fun U => (radiusTime x)⁻¹ • raw ht U)
    ((he z).trans (product_match i m u B c hn' j W φ p hp' z (e' z)))

theorem tape_changes (h : m.Profiles) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) (j : ℕ), j < r.k →
      HasTape W φ m v.p (j+1) (crossRadius v.p.r j) H b (Mark.changeAt r j) := by
  obtain ⟨H,b,N₀,hH,hb,hh⟩ := Mark.tape_sources (L := L) (B := B) W φ m h (by norm_num : (0:ℝ)<1/8) (1/8)
  refine ⟨2*H,b,N₀,by positivity,hb,?_⟩
  intro s v ho hl r j hj
  let x := r.logRadius (j+1)
  have h₀ : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  have ht : 4*(radiusTime x/8) ≤ 1 := by
    have hi := (r.interval (r.incoming hj)).2.trans (v.p.r.unit _ ((hj.trans_le r.prior).trans v.inside))
    change (Real.exp x)^2 ≤ 1 at hi
    unfold radiusTime
    linarith only [hi]
  rw [← Scan.jump_radius r hj]
  exact HasTape.difference W φ m
    (hh ho hl r (j+1) hj x (r.outgoing hj) (Force.eighth x) h₀.le h₀.ge ht)
    (hh ho hl r j hj.le x (r.incoming hj) (Force.eighth x) h₀.le h₀.ge ht)


end Critical.Shield.Alarm.OffBall.Source.Mark


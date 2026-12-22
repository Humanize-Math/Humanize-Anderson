import Critical.AlarmTestingSeries

/-! The original series records each pre-insertion inverse and its
squared response. A second sequence is needed to represent the inverse
immediately after the insertion, at the same time. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Method
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {z : ℕ → Space Ω}

namespace Track
variable {b : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω}

theorem level_hamiltonian (x : Track b ω) (d : ℕ) :
    (x.level d).A = (b.p.pre (b.j-d)).A ω := by
  cases d with
  | zero => rfl
  | succ i => exact x.sample i

def after (x : Track b ω) (hr : Regular b.p) (d : ℕ) :
    Earlier (b.site.window ω) (10*q.setup.δ) := by
  let k := b.j-d
  have hk : k < b.p.r.k := (Nat.sub_le _ _).trans_lt b.inside
  have h := hr.gap k hk (b.p.r.t k) le_rfl (b.p.r.step k hk).1 ω
  let y := Classical.choice (stage (b.p.pre k) ω (b.p.r.pos k)
    (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos) h)
  refine ⟨b.p.r.t k,(b.p.pre k).A ω,y,?_⟩
  rw [← x.level_hamiltonian d]
  exact (x.level d).before

theorem after_prior (x : Track b ω) (hr : Regular b.p) (d : ℕ) :
    (x.after hr d).s ≤ (b.site.window ω).t :=
  b.p.r.increasing (show b.j-d ≤ b.j+1 by omega) b.inside

theorem same_time (x : Track b ω) (hr : Regular b.p) {d : ℕ} (hd : d+1 ≤ b.j) :
    (x.after hr d).s = (x.level (d+1)).s := by
  change b.p.r.t (b.j-d) = (x.past d).s
  rw [x.time,show b.j-(d+1)+1 = b.j-d by omega]

theorem same_layer (x : Track b ω) (hr : Regular b.p) {d : ℕ} (hd : d+1 ≤ b.j) :
    (x.after hr d).A = (b.p.pre (b.j-(d+1)+1)).A ω := by
  rw [show b.j-(d+1)+1 = b.j-d by omega]
  rfl

end Track

namespace Series

structure Both (x : Series v z) (hr : ∀ n, Regular (v n).p) where
  Rpost : ℕ → RealOp
  Spost : ℕ → RealOp
  post : ∀ d, ResponseLimits (w := windows v z)
    (fun n => (x.track n).after (hr n) d) (Rpost d) (Spost d)
  time : ∀ d, ∀ᶠ n in atTop,
    ((x.track n).after (hr n) d).s = ((x.track n).level (d+1)).s
  layer : ∀ d, ∀ᶠ n in atTop, ((x.track n).after (hr n) d).A =
    ((v n).p.pre ((v n).j-(d+1)+1)).A (z n)

theorem select_both (x : Series v z)
    (hr : ∀ n, Regular (v n).p) (hj : Tendsto (fun n => (v n).j) atTop atTop) :
    ∃ ρ : ℕ → ℕ, ∃ hρ : StrictMono ρ, Nonempty ((x.sub hρ).Both (fun n => hr (ρ n))) := by
  obtain ⟨ρ,R,S,hρ,hh⟩ := select_responses (w := windows v z)
    (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
    (fun d n => (x.track n).after (hr n) d) (fun d n => (x.track n).after_prior (hr n) d)
  refine ⟨ρ,hρ,⟨⟨R,S,hh,fun d => ?_,fun d => ?_⟩⟩⟩
  · filter_upwards [(hj.comp hρ.tendsto_atTop).eventually (eventually_ge_atTop (d+1))]
      with n hn
    exact (x.track (ρ n)).same_time (hr (ρ n)) hn
  · filter_upwards [(hj.comp hρ.tendsto_atTop).eventually (eventually_ge_atTop (d+1))]
      with n hn
    exact (x.track (ρ n)).same_layer (hr (ρ n)) hn

end Series
end Critical.Shield.Alarm
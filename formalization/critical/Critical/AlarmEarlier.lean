import Critical.AlarmResponseLimit
import Critical.AlarmRayNorm
import Critical.AlarmTesting

/-! Follow a fixed number of mesh intervals back from the observation.
Only the final increment may be truncated. A single scalar phase and
a single subsequence suffice for the complete countable family. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

section Clock
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {scope : Course Z m → Prop}

private theorem back_times {N τ : ℝ} (r : Mesh s N τ)
    (j d : ℕ) (hj : j+d < r.k) :
    r.t (j+d) = (1+s.g)^d*r.t j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,← r.full (j+d) hj,ih (by omega),pow_succ',mul_assoc]

namespace Visit
variable (v : Visit μ scope)

def phase := v.p.r.t v.j / v.time

theorem phase_mem : v.phase ∈ Set.Icc (1/(1+s.g)) 1 := by
  have hp := v.p.r.pos (v.j+1)
  have hg := s.ratio
  refine ⟨(div_le_div_iff₀ (by positivity) hp).mpr ?_, (div_le_one hp).mpr
    (v.p.r.step v.j v.inside).1⟩
  rw [one_mul,mul_comm (v.p.r.t v.j)]
  exact (v.p.r.step v.j v.inside).2

theorem past_time (d : ℕ) (h : d+1 ≤ v.j) :
    v.p.r.t (v.j-(d+1)+1) / v.time = v.phase / (1+s.g)^d := by
  have he : v.j-(d+1)+1+d = v.j := by omega
  have hh := back_times v.p.r (v.j-(d+1)+1) d (by rw [he]; exact v.inside)
  rw [he] at hh
  have hg := s.ratio
  have hp : 0 < v.time := v.p.r.pos _
  have hx : v.phase = ((1+s.g)^d*v.p.r.t (v.j-(d+1)+1))/v.time := by rw [phase,← hh]
  rw [hx]
  field_simp
  ring

end Visit
end Clock

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω}

structure Track (v : Visit (law P : Measure (Space Ω)) scope) (ω : Space Ω) where
  now : Stage v.p.a ((v.p.pre v.j).A ω) v.time (10*q.setup.δ)
  past : ℕ → Earlier (v.site.window ω) (10*q.setup.δ)
  time : ∀ d, (past d).s = v.p.r.t (v.j-(d+1)+1)
  sample : ∀ d, (past d).A = (v.p.pre (v.j-(d+1))).A ω

theorem track (h : v.p.Origin W φ L B) (ω : Space Ω) : Nonempty (Track v ω) := by
  rcases v with ⟨p,hp,j,hj,u,hv⟩
  change p.Origin W φ L B at h
  obtain ⟨N,i,c,x,G,hG,hn,r,fit,start,hh,hm,_,rfl⟩ := h
  obtain ⟨g⟩ := physical_stage W φ m hG hn r fit start hh hm x ω j hj
  choose e ht ha using fun d =>
    physical_earlier W φ m hG hn r fit start hh hm x ω j hj u (j-(d+1)) (Nat.sub_le _ _)
  exact ⟨⟨g,e,ht,ha⟩⟩

namespace Track
variable (x : Track v ω)

def level : ℕ → Earlier (v.site.window ω) (10*q.setup.δ)
  | 0 => Earlier.current x.now
  | d+1 => x.past d

theorem prior (d : ℕ) : (x.level d).s ≤ (v.site.window ω).t := by
  cases d with
  | zero => exact le_rfl
  | succ d =>
    rw [level,x.time]
    exact v.p.r.increasing (Nat.succ_le_succ (Nat.sub_le _ _)) v.inside

end Track

variable {b : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {z : ℕ → Space Ω}

structure Series (b : ℕ → Visit (law P : Measure (Space Ω)) scope) (z : ℕ → Space Ω) where
  track : ∀ n, Track (b n) (z n)
  α : ℝ
  pos : 0 < α
  phase : Tendsto (fun n => (b n).phase) atTop (𝓝 α)
  R : ℕ → RealOp
  S : ℕ → RealOp
  limits : ∀ j, ResponseLimits (w := fun n => (b n).site.window (z n))
    (fun n => (track n).level j) (R j) (S j)

theorem select_series (hr : ∀ n, (b n).p.Origin W φ L B) (z : ℕ → Space Ω) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Nonempty (Series (b ∘ ρ) (z ∘ ρ)) := by
  obtain ⟨α,hα,t,ht,h⟩ := isCompact_Icc.tendsto_subseq (fun n => (b n).phase_mem)
  have hg := q.setup.ratio
  let d n := Classical.choice (track (hr n) (z n))
  obtain ⟨ρ,R,S,hρ,hh⟩ := select_responses
    (w := fun n => (b (t n)).site.window (z (t n))) (mul_pos (by norm_num) q.setup.pos)
    (fun j n => (d (t n)).level j) (fun j n => (d (t n)).prior j)
  exact ⟨t ∘ ρ,ht.comp hρ,⟨⟨fun n => d (t (ρ n)),α,lt_of_lt_of_le (by positivity) hα.1,
    h.comp hρ.tendsto_atTop,R,S,hh⟩⟩⟩

namespace Series
variable (x : Series b z)

def sub {ρ : ℕ → ℕ} (hρ : StrictMono ρ) : Series (b ∘ ρ) (z ∘ ρ) :=
  ⟨fun n => x.track (ρ n),x.α,x.pos,x.phase.comp hρ.tendsto_atTop,
    x.R,x.S,fun j => (x.limits j).sub hρ⟩

def scale (d : ℕ) := x.α / (1+q.setup.g)^d

theorem positive (d : ℕ) : 0 < x.scale d :=
  div_pos x.pos (pow_pos (add_pos zero_lt_one q.setup.ratio) _)

theorem small : Tendsto x.scale atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < 1+q.setup.g by linarith only [q.setup.ratio]))

theorem ratio (hj : Tendsto (fun n => (b n).j) atTop atTop) (d : ℕ) :
    Tendsto (fun n => ((x.track n).past d).s/(b n).time) atTop (𝓝 (x.scale d)) := by
  refine (x.phase.div_const ((1+q.setup.g)^d)).congr' ?_
  filter_upwards [hj.eventually (eventually_ge_atTop (d+1))] with n hn
  rw [(x.track n).time,(b n).past_time d hn]

end Series
end Critical.Shield.Alarm


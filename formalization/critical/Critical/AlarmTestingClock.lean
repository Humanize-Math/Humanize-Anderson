import Critical.AlarmTestingCosts

/-! The limiting heat widths are determined by the single mesh
phase. The width already used by the retained field is subtracted
at the physical endpoints and tends to zero. -/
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

def fromIndex (n : ℕ) : RareWeightedTestIndex :=
  (Encodable.decode (α := RareWeightedTestIndex) n).getD (0,0,0,0,0)

theorem fromIndex_index (u : RareWeightedTestIndex) : fromIndex (index u) = u := by
  rw [fromIndex,index,Encodable.encodek]
  rfl

structure Timing (v : ℕ → Visit (law P : Measure (Space Ω)) scope) where
  delay : ℝ
  positive : 0 < delay
  phase : Tendsto (fun n => (v n).phase) atTop (𝓝 delay)
  steps : Tendsto (fun n => (v n).j) atTop atTop

namespace Timing
variable (t : Timing v)

def τ : ℕ → ℝ
  | 0 => 1
  | j+1 => t.delay/(1+q.setup.g)^j

theorem τ_pos (j : ℕ) : 0 < t.τ j := by
  cases j with
  | zero => exact zero_lt_one
  | succ i => exact div_pos t.positive (pow_pos (add_pos zero_lt_one q.setup.ratio) _)

theorem converge (j : ℕ) :
    Tendsto (fun n => (v n).stamp j/(v n).time) atTop (𝓝 (t.τ j)) := by
  cases j with
  | zero =>
    exact tendsto_const_nhds.congr' (.of_forall fun n =>
      (div_self (show 0 < (v n).time from (v n).p.r.pos _).ne').symm)
  | succ i =>
    refine (t.phase.div_const ((1+q.setup.g)^i)).congr' ?_
    filter_upwards [t.steps.eventually (eventually_ge_atTop (i+1))] with n hn
    exact ((v n).past_time i hn).symm

theorem agrees {ρ : ℕ → ℕ} (ht : StrictMono ρ) (x : Series (v ∘ ρ) z) (j : ℕ) :
    t.τ j = x.depth j := by
  cases j with
  | zero => rfl
  | succ i =>
    rw [τ,Series.depth,Series.scale,tendsto_nhds_unique (t.phase.comp ht.tendsto_atTop) x.phase]

end Timing

structure Schedule (v : ℕ → Visit (law P : Measure (Space Ω)) scope) where
  timing : Timing v
  a : RareWeightedProbeFamily
  α : ℝ
  pos : 0 < α
  small : α ≤ 1/4
  spent : ℕ → ℝ
  vanishes : Tendsto spent atTop (𝓝 0)

namespace Schedule
variable (b : Schedule v)

def balance (j n : ℕ) := b.α*((v n).stamp j/(v n).time)-b.spent n

theorem balance_limit (j : ℕ) :
    Tendsto (b.balance j) atTop (𝓝 (b.α*b.timing.τ j)) := by
  simpa only [sub_zero] using ((b.timing.converge j).const_mul b.α).sub b.vanishes

def width (j n : ℕ) := if 0 < b.balance j n then b.balance j n else 1

theorem width_ok (j : ℕ) : ∀ᶠ n in atTop, b.width j n = b.balance j n :=
  ((b.balance_limit j).eventually (lt_mem_nhds
    (mul_pos b.pos (b.timing.τ_pos j)))).mono fun _ hn => if_pos hn

def endpoint (j R i : ℕ) : Endpoint where
  f := b.a.test R i
  compact := b.a.compact R i
  B := (b.a.lipschitz R i).choose
  regular := (b.a.lipschitz R i).choose_spec
  t := b.width j
  positive n := by unfold width; split <;> first | assumption | exact zero_lt_one
  final := b.α*b.timing.τ j
  pos := mul_pos b.pos (b.timing.τ_pos j)
  tendsto := (b.balance_limit j).congr' ((b.width_ok j).mono fun _ he => he.symm)

def left (n : ℕ) := let u := fromIndex n; b.endpoint u.1 u.2.1 u.2.2.2.1

def right (n : ℕ) := let u := fromIndex n; b.endpoint u.1 u.2.2.1 u.2.2.2.2

def target (n : ℕ) := Endpoint.target (b.left n) (b.right n)

theorem coordinate (j R Q i k : ℕ) :
    b.target (index (j,R,Q,i,k)) =
      rareLinearDiagonal (mul_pos b.pos (b.timing.τ_pos j))
        (b.α*b.timing.τ j) (b.a.asLp R i) (b.a.asLp Q k) := by
  unfold target left right
  rw [fromIndex_index]
  rfl

theorem matching {ρ : ℕ → ℕ} {X : ℕ → Space Ω → ℕ → ℝ}
    {bad : ℕ → ℕ → Set (Space Ω)}
    (he : Along b.target X bad ρ z h) (x : Series (v ∘ ρ) z) :
    Matches b.a (fun u n => X (ρ n) (z n) (index u))
      (fun j => mul_pos b.pos (x.depth_pos j)) h := by
  intro j R Q i k
  have hh := he.limit (index (j,R,Q,i,k))
  rw [b.coordinate] at hh
  have ht := b.timing.agrees he.mono x j
  have hr {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (huw : u = w) :
      rareLinearDiagonal hu u = rareLinearDiagonal hw w := by subst u; rfl
  rw [hr (mul_pos b.pos (b.timing.τ_pos j)) (mul_pos b.pos (x.depth_pos j))
    (congrArg (b.α * ·) ht)] at hh
  exact hh

end Schedule
end Critical.Shield.Alarm


import PaperAlignment.PrefixThermalTrack
import PaperAlignment.PrefixThermalStep
import PaperAlignment.PrefixThermalSwitch
import PaperAlignment.PrefixThermalNumbers
import Critical.PairSourceTrack

/-! Duhamel bounds at the selected heat fraction on the genuine track, including every jump. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance widthSpeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1050000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length
open Force Force.Mean

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {r : Track v}


open Force Force.Mean Force.Mean.PairPath
variable {C E H : ℝ} {o : PairPath.Order n}

def Speed_σ (r : Track v) (o : PairPath.Order n) (y H : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), x ≤ y →
    PairPath.rawCost (n := n) x (relativeSource_σ μ₀ (r.field j x) (r.velocity j x) x o) ≤ H

def Steps_σ (r : Track v) (o : PairPath.Order n) (E : ℝ) : Prop :=
  ∀ j < r.k, let x := r.logRadius (j+1)
    PairPath.rawCost (n := n) x (fun z => curve_σ μ₀ (r.field (j+1) x) o x z -
      curve_σ μ₀ (r.field j x) o x z) ≤ E

theorem Speed_σ.partial (h : r.Speed_σ o u H) (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hC : 0 ≤ C) (hc : DecayRate_σ n C) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (hxy : x ≤ y) (hy : y ≤ u) :
    PairPath.observe_σ (n := n) y (curve_σ μ₀ (r.field j x) o y) ≤
      PairPath.observe_σ (n := n) y (curve_σ μ₀ (r.field j (r.logRadius j)) o y) +
      (C*H)*(Real.exp (-(y-x))-Real.exp (-(y-r.logRadius j))) := by
  obtain ⟨G,hG,_,he⟩ := ho.reference j
  have hs {t} (ht : t ∈ Icc (r.logRadius j) x) :
      t ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨ht.1,ht.2.trans hx.2⟩
  have hh := hc.motion (μ := μ₀) (B := H) hC (r.partial_segment ho hj) hx hxy o
  have h₀ : r.logRadius j ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨le_rfl,r.ordered j hj⟩
  simp only [Function.comp_apply,clipTime,fixTime_same h₀,fixTime_same hx] at hh
  refine hh ?_ ?_
  · intro t ht
    rw [fixTime_same (hs ht)]
    have g := r.mean_regular_σ ho hmv hj (hs ht)
    exact source_exact_σ o g.input g.real (velocity_real g.input hG he g.real) g.field
  · intro t ht
    rw [fixTime_same (hs ht)]
    exact h j hj t (hs ht) (ht.2.trans (hxy.trans hy))

theorem Steps_σ.one (h : r.Steps_σ o E) (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hC : 0 ≤ C) (hc : DecayRate_σ n C) (hj : j < r.k) (hy : r.logRadius (j+1) ≤ y) :
    let x := r.logRadius (j+1)
    PairPath.observe_σ (n := n) y (curve_σ μ₀ (r.field (j+1) x) o y) ≤
      PairPath.observe_σ (n := n) y (curve_σ μ₀ (r.field j x) o y) + C*E := by
  intro x
  have hs {i : ℕ} (hi : i ≤ r.k) (hx : x ∈ Icc (r.logRadius i) (r.logRadius (i+1))) :
      Exact_σ (curve_σ μ₀ (r.field i x) o) x ∧ Integrable (curve_σ μ₀ (r.field i x) o y) := by
    have g := r.mean_regular_σ ho hmv hi hx
    have hl := input_limited g.input n
    exact ⟨curve_exact_σ o g.field hl,((hl.cont μ₀ (short_time y)).comp
      (Segment.site_cont o)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  obtain ⟨hf,hfi⟩ := hs (i := j+1) hj (r.outgoing hj)
  obtain ⟨hg,hgi⟩ := hs hj.le (r.incoming hj)
  exact (hc.change hC hy hf hg hfi hgi).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h j hj) hC))

theorem Speed_σ.sum (h : r.Speed_σ o u H) (he : r.Steps_σ o E)
    (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hC : 0 ≤ C) (hc : DecayRate_σ n C) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (hxy : x ≤ y) (hy : y ≤ u) :
    PairPath.observe_σ (n := n) y (curve_σ μ₀ (r.field j x) o y) ≤
      PairPath.observe_σ (n := n) y (curve_σ μ₀ (r.field 0 (r.logRadius 0)) o y) + (j:ℝ)*(C*E) +
      (C*H)*(Real.exp (-(y-x))-Real.exp (-(y-r.logRadius 0))) := by
  induction j generalizing x with
  | zero =>
    simpa only [Nat.cast_zero,zero_mul,add_zero] using h.partial ho hmv hC hc hj hx hxy hy
  | succ j ih =>
    have hu := hx.1.trans hxy
    have hv := ih (Nat.le_of_succ_le hj) (r.incoming hj) hu
    have ht := he.one ho hmv hC hc hj hu
    have hs := h.partial ho hmv hC hc hj hx hxy hy
    rw [Nat.cast_succ]
    exact hs.trans ((add_le_add (ht.trans (add_le_add hv le_rfl)) le_rfl).trans_eq (by ring))

theorem Speed_σ.bound (h : r.Speed_σ o u H) (he : r.Steps_σ o E)
    (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hC : 0 ≤ C) (hc : DecayRate_σ n C) (hH : 0 ≤ H) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (hy : x ≤ u) :
    PairPath.observe_σ (n := n) x (curve_σ μ₀ (r.field j x) o x) ≤
      C * (Real.exp (-(x-r.logRadius 0)) *
        fullCost_σ μ₀ (r.field 0 (r.logRadius 0)) (r.logRadius 0) o + (j:ℝ)*E + H) := by
  have h₀ : r.logRadius 0 ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) :=
    ⟨le_rfl,r.ordered 0 (Nat.zero_le _)⟩
  have g := r.mean_regular_σ ho hmv (Nat.zero_le _) h₀
  have hi := hc ((r.mean_start_le hj).trans hx.1)
    (curve_exact_σ o g.field (input_limited g.input n))
  have hs := h.sum he ho hmv hC hc hj hx le_rfl hy
  rw [sub_self,neg_zero,Real.exp_zero] at hs
  refine hs.trans ((add_le_add (add_le_add hi le_rfl)
    (mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos _).le) (mul_nonneg hC hH))).trans_eq ?_)
  unfold fullCost_σ
  ring


end Critical.Shield.Alarm.OffBall.Source.Scan.Track

import Critical.OrdinaryMemory
import Critical.PairSourceTrack

/-! Telescoping the contribution of the initial layer across insertions. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance pairLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 255000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

variable {r : Track v} {k : ℕ}


open Force Force.Mean Force.Mean.PairPath
variable {C E H M : ℝ} {o : PairPath.Order n}

def Layer (r : Track v) (o : PairPath.Order n) (k : ℕ) (y H M : ℝ) : Prop :=
  ∀ j ≤ k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), x ≤ y →
    PairPath.rawCost (n := n) x (relativeSource μ₀ (r.field j x) (r.velocity j x) x o) ≤ H + M*Real.exp (-(x-r.logRadius 0))

theorem Layer.partial (h : r.Layer o k u H M) (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hC : 0 ≤ C) (hc : DecayRate n C) (hj : j ≤ r.k) (hk : j ≤ k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (hxy : x ≤ y) (hy : y ≤ u) :
    PairPath.observe (n := n) y (curve μ₀ (r.field j x) o y) ≤
      PairPath.observe (n := n) y (curve μ₀ (r.field j (r.logRadius j)) o y) +
      (C*H)*(Real.exp (-(y-x))-Real.exp (-(y-r.logRadius j))) +
      (x-r.logRadius j)*(C*M*Real.exp (-(y-r.logRadius 0))) := by
  obtain ⟨G,hG,_,he⟩ := ho.reference j
  have hs {t} (ht : t ∈ Icc (r.logRadius j) x) :
      t ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨ht.1,ht.2.trans hx.2⟩
  have hh := hc.memory (μ := μ₀) (B := H) (E:=M) (o:=r.logRadius 0) hC (r.partial_segment ho hj) hx hxy o
  have h₀ : r.logRadius j ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨le_rfl,r.ordered j hj⟩
  simp only [Function.comp_apply,clipTime,fixTime_same h₀,fixTime_same hx] at hh
  refine hh ?_ ?_
  · intro t ht
    rw [fixTime_same (hs ht)]
    have g := r.mean_regular ho hmv hj (hs ht)
    exact source_exact o g.input g.real (velocity_real g.input hG he g.real) g.field
  · intro t ht
    rw [fixTime_same (hs ht)]
    exact h j hk t (hs ht) (ht.2.trans (hxy.trans hy))

theorem Layer.sum (h : r.Layer o k u H M) (he : r.Steps o E)
    (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hC : 0 ≤ C) (hc : DecayRate n C) (hj : j ≤ r.k) (hk : j ≤ k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (hxy : x ≤ y) (hy : y ≤ u) :
    PairPath.observe (n := n) y (curve μ₀ (r.field j x) o y) ≤
      PairPath.observe (n := n) y (curve μ₀ (r.field 0 (r.logRadius 0)) o y) + (j:ℝ)*(C*E) +
      (C*H)*(Real.exp (-(y-x))-Real.exp (-(y-r.logRadius 0))) +
      (x-r.logRadius 0)*(C*M*Real.exp (-(y-r.logRadius 0))) := by
  induction j generalizing x with
  | zero =>
    simpa only [Nat.cast_zero,zero_mul,add_zero] using h.partial ho hmv hC hc hj hk hx hxy hy
  | succ j ih =>
    have hu := hx.1.trans hxy
    have hv := ih (Nat.le_of_succ_le hj) (Nat.le_of_succ_le hk) (r.incoming hj) hu
    have ht := he.one ho hmv hC hc hj hu
    have hs := h.partial ho hmv hC hc hj hk hx hxy hy
    rw [Nat.cast_succ]
    exact hs.trans ((add_le_add (add_le_add (ht.trans (add_le_add hv le_rfl)) le_rfl) le_rfl).trans_eq (by ring))

theorem Layer.bound (h : r.Layer o k u H M) (he : r.Steps o E)
    (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hC : 0 ≤ C) (hc : DecayRate n C) (hH : 0 ≤ H) (hj : j ≤ r.k) (hk : j ≤ k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (hy : x ≤ u) :
    PairPath.observe (n := n) x (curve μ₀ (r.field j x) o x) ≤
      C * (Real.exp (-(x-r.logRadius 0)) *
        fullCost μ₀ (r.field 0 (r.logRadius 0)) (r.logRadius 0) o + (j:ℝ)*E + H) +
        (x-r.logRadius 0)*(C*M*Real.exp (-(x-r.logRadius 0))) := by
  have h₀ : r.logRadius 0 ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) :=
    ⟨le_rfl,r.ordered 0 (Nat.zero_le _)⟩
  have g := r.mean_regular ho hmv (Nat.zero_le _) h₀
  have hi := hc ((r.mean_start_le hj).trans hx.1)
    (curve_exact o g.field (input_limited g.input n))
  have hs := h.sum he ho hmv hC hc hj hk hx le_rfl hy
  rw [sub_self,neg_zero,Real.exp_zero] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  refine (add_le_add (add_le_add hi le_rfl)
    (mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos _).le) (mul_nonneg hC hH))).trans_eq ?_
  unfold fullCost
  ring


end Critical.Shield.Alarm.OffBall.Source.Scan.Track

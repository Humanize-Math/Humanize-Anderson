import Critical.LocalMaskSupply

/-! Replay of the algorithm on a finite vector of continuous fields. This
gives a Borel model even when the underlying white noise probability space
is not assumed to be a standard Borel space. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)

variable (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

abbrev Tape (j : ℕ) := Fin (j+2) → FieldSample

def base : Sample (Tape j) where
  ref := d
  V ω := -initialEffectivePotential B i.strength i.ε (c-1) (ω 0)
  meas u := ((Seed.continuous_potential B i.strength i.ε (c-1)).neg.measurable.comp
    (measurable_pi_apply 0)).apply_continuousLinearMap u
  symm ω f g := by
    rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,
      inner_neg_left,inner_neg_right]
    unfold initialEffectivePotential
    exact congrArg Neg.neg (torusMultiplication_symmetric _
      (fun z => by simp [clampedPotential]) f g).symm

def channel (k : ℕ) : Fin (j+2) := ⟨min (k+1) (j+1),by omega⟩

def jitter (n : ℝ) (k : ℕ) (u : Tape j) : C(UnitTorus,ℝ) :=
  let q : C(ℂ,ℝ) :=
    ⟨fun z => n⁻¹*(Real.sqrt (r.t (k+1)))^2*z.re,continuous_const.mul Complex.continuous_re⟩
  q.comp (u (channel j k))

theorem jitter_measurable (n : ℝ) (k : ℕ) : Measurable (jitter r j n k) :=
  (ContinuousMap.continuous_postcomp (X := UnitTorus) _).measurable.comp
    (measurable_pi_apply (channel j k))

def rawReplay (n : ℝ) : Rule (Tape j) where
  m k b := (m.rawTest r a n k b).mask m.d (Real.sqrt_pos.mpr (r.pos (k+1))) (jitter r j n k)
  meas k b := (m.rawTest r a n k b).mask_measurable m.d _ _ (jitter_measurable r j n k)
  range k b := (m.rawTest r a n k b).mask_range m.d _ _

def replay (n : ℝ) : Rule (Tape j) where
  m k b := (m.test r a n k b).mask m.d (Real.sqrt_pos.mpr (r.pos (k+1))) (jitter r j n k)
  meas k b := (m.test r a n k b).mask_measurable m.d _ _ (jitter_measurable r j n k)
  range k b := (m.test r a n k b).mask_range m.d _ _

def original := Seed.sample φ (Seed.copy W 0) B i c d

def startAt (k : ℕ) :=
  (((m.replay r a j n).flow r hn (base i B c d j)).layer (base i B c d j) k).start

theorem jitter_data {k : ℕ} (hk : k ≤ j) (u : Space Ω) :
    jitter r j n k (m.data W φ i r j u) = m.input W r n k u := by
  ext z
  have he : (channel j k).val = k+1 := min_eq_left (Nat.succ_le_succ hk)
  simp only [jitter,ContinuousMap.comp_apply,ContinuousMap.coe_mk,data,he,entry,input,aux_apply]

private theorem same_mask {k : ℕ} (hk : k ≤ j) (u : Space Ω)
    (he : (m.startAt i r B c d a hn j k).A (m.data W φ i r j u) =
      (m.prior W r a hn (original W φ i B c d) k).A u) :
    ((m.replay r a j n).paint r hn (base i B c d j)).m k (m.data W φ i r j u) =
      ((m.rule W r a n).paint r hn (original W φ i B c d)).m k u := by
  let v := m.data W φ i r j u
  let p := m.startAt i r B c d a hn j k
  let b := m.prior W r a hn (original W φ i B c d) k
  have hh : (m.test r a n k p).F v = (m.test r a n k b).F u := by
    change p.A v = b.A u at he
    funext y
    simp only [test,Frozen.guarded,Probes.run,he]
  rw [Rule.equation,Rule.equation]
  ext z
  change ψ ((m.test r a n k p).smooth m.d _ v z + j₀ (jitter r j n k (m.data W φ i r j u) z)) =
    ψ ((m.test r a n k b).smooth m.d _ u z + j₀ (m.input W r n k u z))
  rw [m.jitter_data W φ i r j hk,Choice.smooth,Choice.smooth]
  simp only [hh]

theorem same_start (k : ℕ) (hk : k ≤ j) (u : Space Ω) :
    (m.startAt i r B c d a hn j k).A (m.data W φ i r j u) =
      (m.prior W r a hn (original W φ i B c d) k).A u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let f := m.replay r a j n
    let g := m.rule W r a n
    let b := base i B c d j
    let l := original W φ i B c d
    let v := m.data W φ i r j u
    let d₁ := (f.flow r hn b).layer b k
    let d₂ := (g.flow r hn l).layer l k
    have hh := ih (Nat.le_of_succ_le hk)
    have hm := m.same_mask W φ i r B c d a hn j (Nat.le_of_succ_le hk) u hh
    have h₁ : (d₁.full v).K = Screen.multiplication ((f.paint r hn b).m k v) :=
      (f.paint r hn b).full r hn b k v
    have h₂ : (d₂.full u).K = Screen.multiplication ((g.paint r hn l).m k u) :=
      (g.paint r hn l).full r hn l k u
    change d₁.start.A v = d₂.start.A u at hh
    change (f.paint r hn b).m k v = (g.paint r hn l).m k u at hm
    change (d₁.sample (fun _ => true)).A v = (d₂.sample (fun _ => true)).A u
    apply LinearMap.ext
    intro x
    rw [d₁.full_apply _ s.amp,d₂.full_apply _ s.amp,hh,Screen.Change.U,Screen.Change.U,h₁,h₂,hm]
    rfl

def event (t : Fin (r.tiles j).n) :=
  ((((m.replay r a j n).paint r hn (base i B c d j)).masks r).cell j).event t

def active (t : Fin (r.tiles j).n) :=
  ((((m.rule W r a n).paint r hn (original W φ i B c d)).masks r).cell j).event t

theorem event_measurable (t : Fin (r.tiles j).n) :
    MeasurableSet (m.event i r B c d a hn j t) := CellsData.event_measurable _ _

theorem active_eq (t : Fin (r.tiles j).n) :
    m.active W φ i r B c d a hn j t =
      m.data W φ i r j ⁻¹' m.event i r B c d a hn j t := by
  ext u
  have he := m.same_mask W φ i r B c d a hn j le_rfl u
    (m.same_start W φ i r B c d a hn j j le_rfl u)
  rw [Set.mem_preimage,active,event,Paint.active_iff,Paint.active_iff,he]

end Method
end Critical.Shield

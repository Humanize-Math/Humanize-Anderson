import Critical.AlarmPrefix

/-! Margins and available screened inverses for the physical observations.
All earlier times use the very same realization of the painted flow. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {β : ℝ} {s : Setup β} {L B N c x : ℝ} {i : Cutoff}

theorem margin_interval (r : Mesh s N (micro L B i)) (j : ℕ) (hj : j < r.k)
    (hl : 0 ≤ L) (hb : 0 < B) (hi : i.length ≤ 2*N)
    (ho : 1 + Real.log (8*(L+B+1))/2 ≤ β*N/20) (hx : |x| ≤ 2*β/1000) :
    1+x-elapsed i (micro L B i) (r.t (j+1)) ∈ Set.Icc (β/3) (1+2*β/1000) := by
  let t := r.t (j+1)
  have ht : 0 < t := r.pos _
  have hτ := micro_pos hl hb i
  have hw : Real.sqrt t ≤ Real.exp (-β*N) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,show -β*N + -β*N = -2*β*N by ring]
    exact r.last _ hj
  have he : β*N ≤ Real.log (1/Real.sqrt t) := by
    have hh := Real.log_le_log (Real.sqrt_pos.mpr ht) hw
    rw [Real.log_exp] at hh
    rw [one_div,Real.log_inv]
    linarith only [hh]
  have hL := i.length_pos
  have hm := Seed.location (i := i) ht hl hb ho
  have hn : 0 ≤ elapsed i (micro L B i) t :=
    div_nonneg (Real.log_nonneg ((one_le_div (Real.sqrt_pos.mpr hτ)).mpr
      (Real.sqrt_le_sqrt (r.first _ hj)))) hL.le
  obtain ⟨ha,hb'⟩ := abs_le.mp hx
  change 1+x-elapsed i (micro L B i) t ∈ _
  constructor
  · apply le_of_mul_le_mul_left _ hL
    nlinarith only [hm,he,mul_le_mul_of_nonneg_left hi s.beta.le,
      mul_le_mul_of_nonneg_left ha hL.le,mul_nonneg s.beta.le hL.le]
  · linarith only [hb',hn]

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i))
  (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B)
  (start : Start φ (Seed.copy W 0) q.setup L B N i)
  (hp : Principal (matrixKinetic G hG)) (hm : |c-1| ≤ L/i.ε^2)

include fit start hp hm

theorem physical_stage (x : ℝ) (ω : Space Ω) (k : ℕ) (hk : k < r.k) :
    let p := physical W φ m L B N i c x hG hn r
    Nonempty (Stage p.a ((p.pre k).A ω) (r.t (k+1)) (10*q.setup.δ)) := by
  intro p
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  apply stage (p.pre k) ω (r.pos _) (mul_pos (by norm_num) q.setup.pos)
  exact m.gap W r hG hn d fit start.good rfl hp (seed_commutes φ (Seed.copy W 0) B i c _)
    ω (start.clipped hm _ _) k hk.le _ (r.step k hk).1 (r.drift k hk).2

theorem physical_earlier (x : ℝ) (ω : Space Ω) (j : ℕ) (hj : j < r.k)
    (u : Fin (r.tiles j).n) (k : ℕ) (hk : k ≤ j) :
    let p := physical W φ m L B N i c x hG hn r
    ∃ e : Earlier ((p.site j u).window ω) (10*q.setup.δ),
      e.s = r.t (k+1) ∧ e.A = (p.pre k).A ω := by
  intro p
  obtain ⟨g⟩ := physical_stage W φ m hG hn r fit start hp hm x ω k (hk.trans_lt hj)
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := (m.rule W r a ⌊i.length⌋₊).flow r hn d
  let run := f.run d ω hp (start.clipped hm _ _) start.good
    (m.geometry W r hG hn d fit rfl (seed_commutes φ (Seed.copy W 0) B i c _) ω)
  exact ⟨⟨r.t (k+1),(p.pre k).A ω,g,run.evolution.increase hk hj.le⟩,rfl,rfl⟩

end Critical.Shield.Alarm


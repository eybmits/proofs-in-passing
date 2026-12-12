"""Generate local equalities for the checkpoints of a single endpoint sector."""
from fractions import Fraction


def rat_literal(value):
    value = Fraction(value)
    numerator = hex(value.numerator) if value >= 0 else f'(-{hex(-value.numerator)})'
    return f'mkRat {numerator} {hex(value.denominator)}'


def array(values):
    return '#[' + ', '.join(values) + ']'


def spin_literal(spin):
    fields = [str(spin['lo']), str(spin['dim'])]
    for key in ('sq', 'q', 'tri'):
        fields.append(array(rat_literal(q) for q in spin[key]))
    return '⟨' + ', '.join(fields) + '⟩'


def write_modules(work, n, spin, values):
    """The evaluator proposes literals; every equality is proved by kernel reduction."""
    tag = f'Core{n}J{spin}'
    namespace = f'FiveLoss.Endpoint.{tag}'
    options = ['set_option maxHeartbeats 0', 'set_option maxRecDepth 100000']
    opening = [f'namespace {namespace}', 'open Sector', *options]
    ending = [f'end {namespace}', '']
    data = ['import EndpointStages', 'import EndpointInputs', *opening,
            'def geo : Spins := ' + spin_literal(values['g'])]
    payload = []
    for item in values['grams']:
        j = item['j']
        data.append(f'def geo{j} : Spins := ' + spin_literal(item['spin']))
        payload.append(f'({j}, geo{j}, original{n}Q{j})')
    data.append('def gr : List (ℕ × Spins × Input) := ['+', '.join(payload)+']')
    for name in ('r', 'f', 'a', 'sym'):
        row_names = []
        for i, row in enumerate(values[name]):
            row_name = f'{name}Row{i}'
            row_names.append(row_name)
            data.append(f'private def {row_name} : Array ℚ := ' + array(map(rat_literal, row)))
        data.append(f'def {name} : Mat := ' + array(row_names))
    data_path = work/f'{tag}Data.lean'
    data_path.write_text('\n'.join(data + ending))

    statements = {
        'Geometry': [f'geo_ok : buildSpins {n} {spin} = geo', f'gr_ok : gramData compact{n} = gr'],
        'Rotation': [f'r_ok : rotation {n} {spin} geo = r'],
        'Detection': [f'f_ok : detectionForm compact{n} {spin} geo r = f'],
        'Adjoint': [f'a_ok : adjoint {n} {spin} geo gr = a'],
        'Symmetric': ['sym_ok : symmetrize geo r f a = sym'],
        'Average': [f'average_ok : agrees (average {n} geo r sym) N{n}S{spin}.input = true'],
    }
    proofs = []
    for name, claims in statements.items():
        path = work/f'{tag}{name}.lean'
        lines = [f'import {tag}Data', f'import N{n}S{spin}', *opening]
        lines.extend(f'theorem {claim} := by decide +kernel' for claim in claims)
        path.write_text('\n'.join(lines + ending))
        proofs.append(path)

    final = [*(f'import {p.stem}' for p in proofs), f'namespace {namespace}', 'open Sector',
             'open scoped ComplexOrder',
             f'theorem reconstructed : (asMatrix N{n}S{spin}.input.dim (slack compact{n} {spin})).PosDef := by',
             f'  apply posDef_of_agrees _ N{n}S{spin}.positive', '  rw [slack_stages]',
             f'  have hn : compact{n}.n = {n} := rfl',
             '  simp only [hn, geo_ok, r_ok, f_ok, gr_ok, a_ok, sym_ok]',
             '  exact average_ok', '#print axioms reconstructed', *ending]
    final_path = work/f'{tag}Final.lean'
    final_path.write_text('\n'.join(final))
    return data_path, proofs, final_path
